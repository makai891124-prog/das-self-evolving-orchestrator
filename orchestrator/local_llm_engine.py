"""Hardware-Governed Multi-Tier Local GPU LLM & Hypercomplex Adapter Engine.

Integrates the three local neural substrates across the 18-repository DAS/COTG portfolio
under `HardwareLeaseGovernor` (`SAFE_VRAM_CAP_MIB = 14800` on RTX 4070 Ti SUPER 16 GiB):
  - Tier 0 (`tier0_quatso4_350m`, ~1.05 GiB VRAM): `QuatSO4-QuantumAgent-350M` with modular
    SVD core-subspace orthogonal Lie (`so(4)`) + output-tangent adapters (`P_perp = I - U U^T`)
    and 7 deterministic mathematical/quantum tool verifiers (`qagent_tools_v5`).
  - Tier 1 (`tier1_qwen7b_nf4`, ~5.6 GiB VRAM): In-process 4-bit NF4 `Qwen2.5-7B-Instruct`
    with hot-swappable `4x Quaternion H-LoRA` / `8x Octonion Envelope O-LoRA` adapters.
  - Tier 2 (`tier2_qwen4_35b_hyperstream`, ~13.9 GiB VRAM): Managed on-demand loopback
    `qwen4-hyperstream` subprocess serving `Qwen4-35B-A3B-FP8` on `127.0.0.1:8789`.

Zero hardcoded local paths: all model and repository locations resolve dynamically via
`Path.home()` and `resolve_portfolio_root()`.
"""

from __future__ import annotations

import gc
import hashlib
import importlib.util
import json
import math
import os
import subprocess
import sys
import time
import urllib.request
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Tuple

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from orchestrator.hardware_lease_governor import HardwareLeaseGovernor
from orchestrator.portfolio_registry import resolve_portfolio_root


# ---------------------------------------------------------------------------
# Exact Cayley-Dickson Left-Multiplication Basis & Hypercomplex LoRA (H-LoRA 4x / O-LoRA 8x)
# ---------------------------------------------------------------------------

def _cd_conj(x: np.ndarray) -> np.ndarray:
    y = x.copy()
    y[1:] = -y[1:]
    return y


def _cd_mul(x: np.ndarray, y: np.ndarray) -> np.ndarray:
    n = x.shape[0]
    if n == 1:
        return x * y
    h = n // 2
    a, b, c, d = x[:h], x[h:], y[:h], y[h:]
    return np.concatenate(
        [
            _cd_mul(a, c) - _cd_mul(_cd_conj(d), b),
            _cd_mul(d, a) + _cd_mul(b, _cd_conj(c)),
        ]
    )


def build_left_envelope_basis_np(dim: int) -> np.ndarray:
    """Exact left-multiplication basis tensor E of shape (dim, dim, dim) with E[c, i, j] = (e_c * e_j)_i."""
    if dim not in (1, 2, 4, 8):
        raise ValueError(f"Normed division algebra dim must be in (1, 2, 4, 8), got {dim}")
    basis = np.zeros((dim, dim, dim), dtype=np.float64)
    for c in range(dim):
        ec = np.zeros(dim, dtype=np.float64)
        ec[c] = 1.0
        for j in range(dim):
            ej = np.zeros(dim, dtype=np.float64)
            ej[j] = 1.0
            basis[c, :, j] = _cd_mul(ec, ej)
    return basis


class HypercomplexLoRALinear(nn.Module):
    """Wraps a frozen linear layer (including 4-bit NF4 Linear4bit) with an R/H/O-LoRA adapter."""

    def __init__(
        self,
        base_layer: nn.Module,
        rank: int = 16,
        alg_dim: int = 4,
        alpha: float = 32.0,
        basis_E: Optional[torch.Tensor] = None,
    ) -> None:
        super().__init__()
        self.base_layer = base_layer
        self.in_features = int(base_layer.in_features)
        self.out_features = int(base_layer.out_features)
        self.rank = int(rank)
        self.alg_dim = int(alg_dim)
        self.scale = float(alpha) / float(rank)

        if self.alg_dim not in (1, 4, 8):
            raise ValueError(f"alg_dim must be 1 (R), 4 (H), or 8 (O), got {alg_dim}")
        if (
            self.in_features % self.alg_dim != 0
            or self.out_features % self.alg_dim != 0
            or self.rank % self.alg_dim != 0
        ):
            raise ValueError(
                f"Dimensions (in={self.in_features}, out={self.out_features}, rank={self.rank}) "
                f"must be divisible by alg_dim={self.alg_dim}"
            )

        try:
            dev = next(base_layer.parameters()).device
        except StopIteration:
            dev = torch.device("cpu")
        dtype = torch.bfloat16 if dev.type == "cuda" else torch.float32

        if self.alg_dim == 1:
            self.A = nn.Parameter(torch.empty(self.rank, self.in_features, device=dev, dtype=dtype))
            self.B = nn.Parameter(torch.zeros(self.out_features, self.rank, device=dev, dtype=dtype))
            nn.init.kaiming_uniform_(self.A, a=math.sqrt(5))
            self.register_buffer("basis_E", None)
        else:
            d = self.alg_dim
            if basis_E is None:
                basis_E = torch.from_numpy(build_left_envelope_basis_np(d))
            r_b = self.rank // d
            in_b = self.in_features // d
            out_b = self.out_features // d
            self.A = nn.Parameter(torch.empty(r_b, in_b, d, device=dev, dtype=dtype))
            self.B = nn.Parameter(torch.zeros(out_b, r_b, d, device=dev, dtype=dtype))
            bound = 1.0 / math.sqrt(self.in_features)
            nn.init.uniform_(self.A, -bound, bound)
            self.register_buffer("basis_E", basis_E.to(device=dev, dtype=dtype))

    def trainable_param_count(self) -> int:
        return int(self.A.numel() + self.B.numel())

    def dense_equivalent_param_count(self) -> int:
        return int(self.rank * self.in_features + self.out_features * self.rank)

    def _materialize_weight(self, params: torch.Tensor) -> torch.Tensor:
        d = self.alg_dim
        out_b, in_b, _ = params.shape
        blocks = torch.einsum("oid,djk->ojik", params, self.basis_E)
        return blocks.reshape(out_b * d, in_b * d)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        base_out = self.base_layer(x)
        x_cast = x.to(dtype=self.A.dtype)
        if self.alg_dim == 1:
            h = F.linear(x_cast, self.A)
            delta = F.linear(h, self.B) * self.scale
        else:
            w_a = self._materialize_weight(self.A)
            w_b = self._materialize_weight(self.B)
            h = F.linear(x_cast, w_a)
            delta = F.linear(h, w_b) * self.scale
        return base_out + delta.to(dtype=base_out.dtype)


def inject_hypercomplex_lora(
    model: nn.Module,
    target_module_names: Iterable[str] = ("q_proj", "k_proj", "v_proj", "o_proj"),
    rank: int = 16,
    alg_dim: int = 4,
    alpha: float = 32.0,
) -> Dict[str, Any]:
    """Freeze base parameters and inject HypercomplexLoRALinear into matching submodules."""
    for p in model.parameters():
        p.requires_grad = False

    target_set = set(target_module_names)
    basis_e = torch.from_numpy(build_left_envelope_basis_np(alg_dim)) if alg_dim > 1 else None

    wrapped = 0
    trainable = 0
    dense_equiv = 0

    for _, parent_mod in list(model.named_modules()):
        for child_name, child_mod in list(parent_mod.named_children()):
            if child_name in target_set and hasattr(child_mod, "in_features") and hasattr(child_mod, "out_features"):
                if isinstance(child_mod, HypercomplexLoRALinear):
                    continue
                if (
                    child_mod.in_features % alg_dim == 0
                    and child_mod.out_features % alg_dim == 0
                    and rank % alg_dim == 0
                ):
                    adapter = HypercomplexLoRALinear(
                        child_mod, rank=rank, alg_dim=alg_dim, alpha=alpha, basis_E=basis_e
                    )
                    setattr(parent_mod, child_name, adapter)
                    wrapped += 1
                    trainable += adapter.trainable_param_count()
                    dense_equiv += adapter.dense_equivalent_param_count()

    return {
        "wrapped_layers": wrapped,
        "trainable_params": trainable,
        "dense_equiv_params": dense_equiv,
        "compression_ratio": round(dense_equiv / max(trainable, 1), 3),
    }


def snapshot_lora_state(model: nn.Module) -> Dict[str, torch.Tensor]:
    snap: Dict[str, torch.Tensor] = {}
    for name, mod in model.named_modules():
        if isinstance(mod, HypercomplexLoRALinear):
            snap[f"{name}.A"] = mod.A.detach().cpu().clone()
            snap[f"{name}.B"] = mod.B.detach().cpu().clone()
    return snap


def restore_lora_state(model: nn.Module, snapshot: Dict[str, torch.Tensor]) -> None:
    with torch.no_grad():
        for name, mod in model.named_modules():
            if isinstance(mod, HypercomplexLoRALinear):
                mod.A.copy_(snapshot[f"{name}.A"].to(device=mod.A.device, dtype=mod.A.dtype))
                mod.B.copy_(snapshot[f"{name}.B"].to(device=mod.B.device, dtype=mod.B.dtype))


def lora_state_sha256(snapshot: Dict[str, torch.Tensor]) -> str:
    h = hashlib.sha256()
    for k in sorted(snapshot.keys()):
        t = snapshot[k].detach().cpu().contiguous().to(torch.float32)
        h.update(k.encode("utf-8"))
        h.update(t.numpy().tobytes())
    return h.hexdigest()


def max_lora_delta(snap_a: Dict[str, torch.Tensor], snap_b: Dict[str, torch.Tensor]) -> float:
    if set(snap_a.keys()) != set(snap_b.keys()):
        raise ValueError("Snapshot keys mismatch")
    mx = 0.0
    for k in snap_a:
        diff = (snap_a[k].float() - snap_b[k].float()).abs().max().item()
        if diff > mx:
            mx = float(diff)
    return mx


def evaluate_slow_promotion_gate(eval_base: Dict[str, Any], eval_cand: Dict[str, Any]) -> Tuple[bool, str]:
    """Strict external promotion gate: zero anchor regression AND strict discrete unseen accuracy gain."""
    if eval_cand["anchor_acc"] < eval_base["anchor_acc"]:
        return False, "REJECTED_ANCHOR_REGRESSION"
    if eval_cand["unseen_acc"] <= eval_base["unseen_acc"]:
        return False, "REJECTED_NLL_ONLY_NO_TASK_GAIN"
    return True, "PROMOTED"


# ---------------------------------------------------------------------------
# Dynamic Local Snapshot & Sibling Model Resolution (Zero Hardcoded Paths)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LocalLLMGeneration:
    text: str
    backend: str
    model_name: str
    adapter_loaded: bool
    adapter_sha256: Optional[str]
    latency_s: float
    prompt_tokens: int
    completion_tokens: int
    peak_vram_mib: float
    response_sha256: str


def find_local_hf_snapshot(preferred_models: Optional[List[str]] = None) -> Optional[Path]:
    """Locate a cached HuggingFace snapshot under `Path.home()/.cache/huggingface/hub` offline."""
    hub = Path.home() / ".cache" / "huggingface" / "hub"
    if not hub.is_dir():
        return None
    candidates = preferred_models or [
        "models--Qwen--Qwen2.5-7B-Instruct",
        "models--Qwen--Qwen2.5-1.5B-Instruct",
    ]
    for name in candidates:
        snaps = hub / name / "snapshots"
        if snaps.is_dir():
            for d in sorted(p for p in snaps.iterdir() if p.is_dir()):
                if (d / "config.json").is_file():
                    return d
    return None


def resolve_quatso4_350m_dir(portfolio_root: Optional[Path] = None) -> Path:
    root = resolve_portfolio_root(portfolio_root)
    return root / "quat-qft-sim" / "hf_release" / "QuatSO4-QuantumAgent-350M"


def resolve_qwen35b_assets(portfolio_root: Optional[Path] = None) -> Tuple[Path, Path]:
    root = resolve_portfolio_root(portfolio_root)
    exe_name = "qwen4-hyperstream.exe" if os.name == "nt" else "qwen4-hyperstream"
    exe_path = root / "qwen4-hyperstream" / "target" / "release" / exe_name
    weights_dir = root / "models" / "Qwen4-35B-A3B-FP8"
    return exe_path, weights_dir


def resolve_coder7b_gguf_assets(portfolio_root: Optional[Path] = None) -> Tuple[Path, Path, Path]:
    root = resolve_portfolio_root(portfolio_root)
    exe_name = "qwen4-hyperstream.exe" if os.name == "nt" else "qwen4-hyperstream"
    exe_path = root / "qwen4-hyperstream" / "target" / "release" / exe_name
    gguf_path = root / "models" / "sages" / "qwen2.5-coder-7b-instruct-q4_k_m.gguf"
    tok_path = root / "models" / "sages" / "coder_tokenizer.json"
    return exe_path, gguf_path, tok_path


def default_promoted_hlora_path(orchestrator_root: Optional[Path] = None) -> Path:
    orch = (orchestrator_root or Path(__file__).resolve().parents[1]).resolve()
    return orch / "checkpoints" / "promoted_H-LoRA_r16_qwen25_7b_v2.pt"


def default_promoted_quatso4_adapter_path(orchestrator_root: Optional[Path] = None) -> Path:
    orch = (orchestrator_root or Path(__file__).resolve().parents[1]).resolve()
    target = orch / "checkpoints" / "promoted_quatso4_350m_orth_nl_v2.pt"
    if not target.is_file():
        parts = sorted((orch / "checkpoints").glob("promoted_quatso4_350m_orth_nl_v2.pt.part*"))
        if parts:
            raw = b"".join(p.read_bytes() for p in parts)
            expected_file_sha = (orch / "checkpoints" / "promoted_quatso4_350m_orth_nl_v2.sha256").read_text(
                encoding="utf-8"
            ).strip().split()[0]
            actual_sha = hashlib.sha256(raw).hexdigest()
            if actual_sha != expected_file_sha:
                raise RuntimeError(
                    f"Checkpoint shard SHA-256 mismatch: expected {expected_file_sha}, got {actual_sha}"
                )
            tmp = target.with_suffix(".pt.tmp")
            tmp.write_bytes(raw)
            tmp.replace(target)
    return target


# ---------------------------------------------------------------------------
# Tier-1 Backend: In-Process 4-bit NF4 Qwen2.5-7B-Instruct (+ Promoted H-LoRA)
# ---------------------------------------------------------------------------

class Tier1Qwen7BNF4Backend:
    """VRAM-governed 4-bit NF4 `Qwen2.5-7B-Instruct` engine (~5.6 GiB VRAM) with optional `4x H-LoRA`."""

    def __init__(
        self,
        governor: Optional[HardwareLeaseGovernor] = None,
        holder_id: str = "tier1-qwen7b-engine",
        model_path: Optional[Path] = None,
        adapter_path: Optional[Path] = None,
        auto_load_promoted_adapter: bool = True,
        orchestrator_root: Optional[Path] = None,
    ) -> None:
        self.governor = governor
        self.holder_id = holder_id
        self.model_path = model_path or find_local_hf_snapshot(["models--Qwen--Qwen2.5-7B-Instruct"])
        if self.model_path is None or not self.model_path.is_dir():
            raise FileNotFoundError("Local cached Qwen2.5-7B-Instruct snapshot not found in HuggingFace hub cache.")
        self.model_name = self.model_path.parent.parent.name.replace("models--", "").replace("--", "/")
        if adapter_path is not None:
            self.adapter_path: Optional[Path] = Path(adapter_path)
        elif auto_load_promoted_adapter:
            cand = default_promoted_hlora_path(orchestrator_root)
            self.adapter_path = cand if cand.is_file() else None
        else:
            self.adapter_path = None

        self.tokenizer: Any = None
        self.model: Any = None
        self.adapter_loaded: bool = False
        self.adapter_sha256: Optional[str] = None
        self.lora_info: Optional[Dict[str, Any]] = None
        self._lease_held: bool = False

    def load(self) -> None:
        if self.model is not None:
            return
        if self.governor is not None and not self._lease_held:
            ok, msg = self.governor.acquire_lease(self.holder_id, "tier1_qwen7b_nf4", ttl_seconds=3600.0)
            if not ok:
                raise RuntimeError(f"Tier-1 GPU lease denied: {msg}")
            self._lease_held = True

        from transformers import AutoModelForCausalLM, AutoTokenizer, BitsAndBytesConfig

        os.environ["HF_HUB_OFFLINE"] = "1"
        os.environ["TRANSFORMERS_OFFLINE"] = "1"
        os.environ["HF_HUB_DISABLE_PROGRESS_BARS"] = "1"
        os.environ["TQDM_DISABLE"] = "1"

        if torch.cuda.is_available():
            torch.cuda.empty_cache()
            torch.cuda.reset_peak_memory_stats()

        self.tokenizer = AutoTokenizer.from_pretrained(str(self.model_path), local_files_only=True)
        if self.tokenizer.pad_token is None:
            self.tokenizer.pad_token = self.tokenizer.eos_token

        if torch.cuda.is_available():
            bnb = BitsAndBytesConfig(
                load_in_4bit=True,
                bnb_4bit_quant_type="nf4",
                bnb_4bit_use_double_quant=True,
                bnb_4bit_compute_dtype=torch.bfloat16,
            )
            self.model = AutoModelForCausalLM.from_pretrained(
                str(self.model_path),
                quantization_config=bnb,
                dtype=torch.bfloat16,
                device_map={"": 0},
                local_files_only=True,
            )
            gc.collect()
            torch.cuda.empty_cache()
            torch.cuda.reset_peak_memory_stats()
        else:
            self.model = AutoModelForCausalLM.from_pretrained(
                str(self.model_path),
                torch_dtype=torch.float32,
                local_files_only=True,
            )

        if self.adapter_path is not None and self.adapter_path.is_file():
            ckpt = torch.load(str(self.adapter_path), map_location="cpu", weights_only=True)
            meta = ckpt.get("meta", {}) if isinstance(ckpt, dict) else {}
            state = ckpt.get("lora_state", ckpt) if isinstance(ckpt, dict) else ckpt
            alg_dim = int(meta.get("alg_dim", 4))
            rank = int(meta.get("rank", 16))
            alpha = float(meta.get("alpha", 32.0))
            targets = tuple(meta.get("target_modules", ("q_proj", "k_proj", "v_proj", "o_proj")))
            self.lora_info = inject_hypercomplex_lora(
                self.model, target_module_names=targets, rank=rank, alg_dim=alg_dim, alpha=alpha
            )
            restore_lora_state(self.model, state)
            self.adapter_loaded = True
            self.adapter_sha256 = str(meta.get("sha256") or lora_state_sha256(snapshot_lora_state(self.model)))

        self.model.eval()

    def generate(
        self,
        system_prompt: str,
        user_prompt: str,
        max_new_tokens: int = 512,
        temperature: float = 0.0,
        seed: Optional[int] = None,
    ) -> LocalLLMGeneration:
        self.load()
        if seed is not None:
            torch.manual_seed(int(seed))
            if torch.cuda.is_available():
                torch.cuda.manual_seed_all(int(seed))

        messages = [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_prompt},
        ]
        prompt_text = self.tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True)
        enc = self.tokenizer(prompt_text, return_tensors="pt")
        dev = next(self.model.parameters()).device
        inputs = {k: v.to(dev) for k, v in enc.items()}
        prompt_len = int(inputs["input_ids"].shape[1])

        t0 = time.perf_counter()
        with torch.no_grad():
            gen_kwargs: Dict[str, Any] = {
                "max_new_tokens": int(max_new_tokens),
                "pad_token_id": self.tokenizer.pad_token_id,
                "eos_token_id": self.tokenizer.eos_token_id,
            }
            if temperature <= 0.0:
                gen_kwargs["do_sample"] = False
            else:
                gen_kwargs["do_sample"] = True
                gen_kwargs["temperature"] = float(temperature)
                gen_kwargs["top_p"] = 0.9
            out_ids = self.model.generate(**inputs, **gen_kwargs)
        if torch.cuda.is_available():
            torch.cuda.synchronize()
        dt = time.perf_counter() - t0

        new_tokens = out_ids[0][prompt_len:]
        text = self.tokenizer.decode(new_tokens, skip_special_tokens=True)
        peak_mib = float(torch.cuda.max_memory_allocated() / (1024 * 1024)) if torch.cuda.is_available() else 0.0
        return LocalLLMGeneration(
            text=text,
            backend="tier1_qwen7b_nf4_cuda" if torch.cuda.is_available() else "tier1_qwen7b_cpu",
            model_name=self.model_name,
            adapter_loaded=self.adapter_loaded,
            adapter_sha256=self.adapter_sha256,
            latency_s=round(dt, 4),
            prompt_tokens=prompt_len,
            completion_tokens=int(new_tokens.shape[0]),
            peak_vram_mib=round(peak_mib, 2),
            response_sha256=hashlib.sha256(text.encode("utf-8")).hexdigest(),
        )

    def generate_batch(
        self,
        system_prompt: str,
        user_prompts: List[str],
        max_new_tokens: int = 512,
        temperature: float = 0.0,
        seed: Optional[int] = None,
        batch_chunk_size: int = 8,
    ) -> List[LocalLLMGeneration]:
        """High-throughput left-padded batched GPU generation (~8-10x faster on 4-bit NF4)."""
        if not user_prompts:
            return []
        self.load()
        if seed is not None:
            torch.manual_seed(int(seed))
            if torch.cuda.is_available():
                torch.cuda.manual_seed_all(int(seed))

        dev = next(self.model.parameters()).device
        results: List[LocalLLMGeneration] = []
        orig_side = self.tokenizer.padding_side
        self.tokenizer.padding_side = "left"
        try:
            for start in range(0, len(user_prompts), batch_chunk_size):
                chunk = user_prompts[start : start + batch_chunk_size]
                texts = [
                    self.tokenizer.apply_chat_template(
                        [{"role": "system", "content": system_prompt}, {"role": "user", "content": up}],
                        tokenize=False,
                        add_generation_prompt=True,
                    )
                    for up in chunk
                ]
                enc = self.tokenizer(texts, padding=True, return_tensors="pt")
                inputs = {k: v.to(dev) for k, v in enc.items()}
                padded_len = int(inputs["input_ids"].shape[1])

                t0 = time.perf_counter()
                with torch.no_grad():
                    gen_kwargs: Dict[str, Any] = {
                        "max_new_tokens": int(max_new_tokens),
                        "pad_token_id": self.tokenizer.pad_token_id,
                        "eos_token_id": self.tokenizer.eos_token_id,
                    }
                    if temperature <= 0.0:
                        gen_kwargs["do_sample"] = False
                    else:
                        gen_kwargs["do_sample"] = True
                        gen_kwargs["temperature"] = float(temperature)
                        gen_kwargs["top_p"] = 0.9
                    out_ids = self.model.generate(**inputs, **gen_kwargs)
                if torch.cuda.is_available():
                    torch.cuda.synchronize()
                dt = time.perf_counter() - t0
                per_item_dt = round(dt / max(len(chunk), 1), 4)
                peak_mib = float(torch.cuda.max_memory_allocated() / (1024 * 1024)) if torch.cuda.is_available() else 0.0

                for row_idx in range(len(chunk)):
                    new_toks = out_ids[row_idx][padded_len:]
                    txt = self.tokenizer.decode(new_toks, skip_special_tokens=True)
                    results.append(
                        LocalLLMGeneration(
                            text=txt,
                            backend="tier1_qwen7b_nf4_cuda_batched" if torch.cuda.is_available() else "tier1_qwen7b_cpu",
                            model_name=self.model_name,
                            adapter_loaded=self.adapter_loaded,
                            adapter_sha256=self.adapter_sha256,
                            latency_s=per_item_dt,
                            prompt_tokens=int(enc["attention_mask"][row_idx].sum().item()),
                            completion_tokens=int(new_toks.shape[0]),
                            peak_vram_mib=round(peak_mib, 2),
                            response_sha256=hashlib.sha256(txt.encode("utf-8")).hexdigest(),
                        )
                    )
        finally:
            self.tokenizer.padding_side = orig_side
        return results

    def unload(self) -> None:
        self.model = None
        self.tokenizer = None
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()
        if self.governor is not None and self._lease_held:
            self.governor.release_lease(self.holder_id)
            self._lease_held = False


# ---------------------------------------------------------------------------
# Tier-0 Backend: QuatSO4-QuantumAgent-350M (+ Promoted SVD Orthogonal Adapter)
# ---------------------------------------------------------------------------

def save_quatso4_modular_adapters(
    model: nn.Module,
    ckpt_path: Path,
    stage_name: str,
    lie_rank: int,
    output_rank: int,
    extra_meta: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    """Save modular `SubspaceOrthogonalLieAdapter` + `SubspaceOrthogonalOutputAdapter` weights & `u_core` bases."""
    ckpt_path.parent.mkdir(parents=True, exist_ok=True)
    lie_states: Dict[str, Dict[str, torch.Tensor]] = {}
    core_bases: Dict[str, torch.Tensor] = {}

    for idx, layer in enumerate(model.model.layers):
        if hasattr(layer.mixer, "lie_adapters"):
            for ad in layer.mixer.lie_adapters:
                if getattr(ad, "stage_name", "") == stage_name:
                    key = f"layer_{idx}"
                    lie_states[key] = {k: v.detach().cpu().clone() for k, v in ad.state_dict().items()}
                    if ad.u_core.numel() > 0:
                        core_bases[key] = ad.u_core.detach().cpu().clone()

    output_state: Dict[str, torch.Tensor] = {}
    for ad in getattr(model.model, "output_adapters", []):
        if getattr(ad, "stage_name", "") == stage_name:
            output_state = {k: v.detach().cpu().clone() for k, v in ad.state_dict().items()}
            if ad.u_core.numel() > 0:
                core_bases["output"] = ad.u_core.detach().cpu().clone()

    h = hashlib.sha256()
    for k in sorted(lie_states.keys()):
        for sk in sorted(lie_states[k].keys()):
            h.update(f"{k}.{sk}".encode("utf-8"))
            h.update(lie_states[k][sk].contiguous().float().numpy().tobytes())
    for sk in sorted(output_state.keys()):
        h.update(f"output.{sk}".encode("utf-8"))
        h.update(output_state[sk].contiguous().float().numpy().tobytes())
    sha = h.hexdigest()

    payload = {
        "meta": {
            "stage_name": stage_name,
            "lie_rank": int(lie_rank),
            "output_rank": int(output_rank),
            "sha256": sha,
            "base_model": "QuatSO4-QuantumAgent-350M",
            **(extra_meta or {}),
        },
        "core_bases": core_bases,
        "lie_states": lie_states,
        "output_state": output_state,
    }
    torch.save(payload, str(ckpt_path))
    return {
        "checkpoint_path": str(ckpt_path),
        "checkpoint_mb": round(ckpt_path.stat().st_size / (1024 * 1024), 3),
        "sha256": sha,
    }


def load_quatso4_modular_adapters(model: nn.Module, ckpt_path: Path) -> Dict[str, Any]:
    """Attach and restore modular orthogonal adapters onto `QuatSO4v2ForCausalLM`."""
    ckpt = torch.load(str(ckpt_path), map_location="cpu", weights_only=True)
    meta = ckpt["meta"]
    stage_name = str(meta["stage_name"])
    lie_rank = int(meta["lie_rank"])
    output_rank = int(meta["output_rank"])
    core_bases = ckpt.get("core_bases", {})

    model.unfold_matchgate()
    model.attach_modular_stage_adapters(
        stage_name=stage_name,
        lie_rank=lie_rank,
        output_rank=output_rank,
        core_bases=core_bases,
    )
    dev = next(model.parameters()).device
    dtype = next(model.parameters()).dtype

    for idx, layer in enumerate(model.model.layers):
        key = f"layer_{idx}"
        if key in ckpt["lie_states"] and hasattr(layer.mixer, "lie_adapters"):
            for ad in layer.mixer.lie_adapters:
                if getattr(ad, "stage_name", "") == stage_name:
                    st = ckpt["lie_states"][key]
                    if "u_core" in st and st["u_core"].numel() > 0:
                        ad.set_core_basis(st["u_core"])
                    with torch.no_grad():
                        for pname, p in ad.named_parameters():
                            if pname in st:
                                p.copy_(st[pname].to(device=dev, dtype=dtype))

    out_st = ckpt.get("output_state", {})
    if out_st:
        for ad in getattr(model.model, "output_adapters", []):
            if getattr(ad, "stage_name", "") == stage_name:
                if "u_core" in out_st and out_st["u_core"].numel() > 0:
                    ad.set_core_basis(out_st["u_core"])
                with torch.no_grad():
                    for pname, p in ad.named_parameters():
                        if pname in out_st:
                            p.copy_(out_st[pname].to(device=dev, dtype=dtype))

    model.fold_matchgate_for_inference()
    model.eval()
    return meta


class Tier0QuatSO4AgentBackend:
    """VRAM-governed `QuatSO4-QuantumAgent-350M` runtime (~1.05 GiB VRAM) with 7 exact tool verifiers."""

    def __init__(
        self,
        governor: Optional[HardwareLeaseGovernor] = None,
        holder_id: str = "tier0-quatso4-engine",
        portfolio_root: Optional[Path] = None,
        adapter_path: Optional[Path] = None,
        auto_load_promoted_adapter: bool = True,
        orchestrator_root: Optional[Path] = None,
    ) -> None:
        self.governor = governor
        self.holder_id = holder_id
        self.model_dir = resolve_quatso4_350m_dir(portfolio_root)
        if not self.model_dir.is_dir():
            raise FileNotFoundError(f"QuatSO4-QuantumAgent-350M directory not found: {self.model_dir}")

        if adapter_path is not None:
            self.adapter_path: Optional[Path] = Path(adapter_path)
        elif auto_load_promoted_adapter:
            cand = default_promoted_quatso4_adapter_path(orchestrator_root)
            self.adapter_path = cand if cand.is_file() else None
        else:
            self.adapter_path = None

        self.agent: Any = None
        self.tools_mod: Any = None
        self.adapter_loaded: bool = False
        self.adapter_sha256: Optional[str] = None
        self._lease_held: bool = False

    def _load_sibling_module(self, mod_name: str, file_path: Path) -> Any:
        if str(self.model_dir) not in sys.path:
            sys.path.insert(0, str(self.model_dir))
        spec = importlib.util.spec_from_file_location(mod_name, str(file_path))
        if spec is None or spec.loader is None:
            raise ImportError(f"Cannot load module {mod_name} from {file_path}")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod

    def load(self) -> None:
        if self.agent is not None:
            return
        if self.governor is not None and not self._lease_held:
            ok, msg = self.governor.acquire_lease(self.holder_id, "tier0_quatso4_350m", ttl_seconds=3600.0)
            if not ok:
                raise RuntimeError(f"Tier-0 GPU lease denied: {msg}")
            self._lease_held = True

        os.environ["HF_HUB_OFFLINE"] = "1"
        os.environ["TRANSFORMERS_OFFLINE"] = "1"

        self.tools_mod = self._load_sibling_module("qagent_tools_v5", self.model_dir / "qagent_tools_v5.py")
        cli_mod = self._load_sibling_module("agent_cli_v6", self.model_dir / "agent_cli_v6.py")
        dev = "cuda" if torch.cuda.is_available() else "cpu"
        self.agent = cli_mod.QuantumCoupledAgentV6.from_pretrained(
            str(self.model_dir), device=dev, fold_matchgate=(self.adapter_path is None)
        )
        if self.adapter_path is not None and self.adapter_path.is_file():
            meta = load_quatso4_modular_adapters(self.agent.model, self.adapter_path)
            self.adapter_loaded = True
            self.adapter_sha256 = str(meta.get("sha256", ""))

    def query_tool_agent(
        self,
        user_prompt: str,
        temperature: float = 0.0,
        seed: Optional[int] = None,
        max_new_tokens: int = 240,
    ) -> Dict[str, Any]:
        self.load()
        if seed is not None:
            torch.manual_seed(int(seed))
            if torch.cuda.is_available():
                torch.cuda.manual_seed_all(int(seed))
        t0 = time.perf_counter()
        out = self.agent.chat(user_prompt, max_new_tokens=max_new_tokens, temperature=temperature, max_tool_rounds=1)
        out["latency_s"] = round(time.perf_counter() - t0, 4)
        out["adapter_loaded"] = self.adapter_loaded
        out["adapter_sha256"] = self.adapter_sha256
        return out

    def unload(self) -> None:
        self.agent = None
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()
        if self.governor is not None and self._lease_held:
            self.governor.release_lease(self.holder_id)
            self._lease_held = False


# ---------------------------------------------------------------------------
# Tier-2 Controller: On-Demand Loopback `qwen4-hyperstream` (`Qwen4-35B-A3B-FP8`)
# ---------------------------------------------------------------------------

_LOOPBACK_NO_PROXY_OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}))


class Tier2Qwen35BHyperstreamController:
    """On-demand subprocess manager for `qwen4-hyperstream` (`Qwen4-35B-A3B-FP8` or `Coder-7B-GGUF` on loopback)."""

    def __init__(
        self,
        governor: Optional[HardwareLeaseGovernor] = None,
        holder_id: str = "tier2-qwen35b-hyperstream",
        portfolio_root: Optional[Path] = None,
        port: int = 8789,
        vram_expert_mb: int = 7200,
        use_coder7b_gguf: bool = False,
        enable_mtp: bool = True,
        router_mass_cutoff: float = 0.92,
    ) -> None:
        self.governor = governor
        self.holder_id = holder_id
        self.exe_path, self.weights_dir = resolve_qwen35b_assets(portfolio_root)
        _, self.coder_gguf_path, self.coder_tok_path = resolve_coder7b_gguf_assets(portfolio_root)
        self.port = int(port)
        self.vram_expert_mb = int(vram_expert_mb)
        self.use_coder7b_gguf = bool(use_coder7b_gguf)
        self.enable_mtp = bool(enable_mtp)
        self.router_mass_cutoff = float(router_mass_cutoff)
        self._proc: Optional[subprocess.Popen[str]] = None
        self._lease_held: bool = False

    def is_available_on_disk(self) -> bool:
        if self.use_coder7b_gguf:
            return self.exe_path.is_file() and self.coder_gguf_path.is_file()
        return self.exe_path.is_file() and self.weights_dir.is_dir()

    def is_healthy(self, timeout_sec: float = 1.5) -> bool:
        url = f"http://127.0.0.1:{self.port}/v1/models"
        try:
            req = urllib.request.Request(url, method="GET")
            with _LOOPBACK_NO_PROXY_OPENER.open(req, timeout=timeout_sec) as resp:
                return 200 <= resp.status < 300
        except Exception:
            return False

    def start(self, startup_timeout_sec: float = 160.0) -> bool:
        if self.is_healthy():
            return True
        if not self.is_available_on_disk():
            return False
        if self.governor is not None and not self._lease_held:
            tier_name = "tier1_qwen7b_nf4" if self.use_coder7b_gguf else "tier2_qwen4_35b_hyperstream"
            ok, msg = self.governor.acquire_lease(
                self.holder_id, tier_name, ttl_seconds=3600.0
            )
            if not ok:
                raise RuntimeError(f"Hyperstream GPU lease denied: {msg}")
            self._lease_held = True

        if self.use_coder7b_gguf:
            cmd = [
                str(self.exe_path),
                "--gguf",
                str(self.coder_gguf_path),
                "--tokenizer",
                str(self.coder_tok_path),
                "--bind",
                f"127.0.0.1:{self.port}",
            ]
        else:
            cmd = [
                str(self.exe_path),
                "--model-dir",
                str(self.weights_dir),
                "--bind",
                f"127.0.0.1:{self.port}",
                "--vram-expert-mb",
                str(self.vram_expert_mb),
                "--router-mass-cutoff",
                f"{self.router_mass_cutoff:.2f}",
            ]
            if self.enable_mtp:
                cmd.append("--enable-mtp")

        self._proc = subprocess.Popen(
            cmd,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            text=True,
        )
        deadline = time.time() + startup_timeout_sec
        while time.time() < deadline:
            if self._proc.poll() is not None:
                self.stop()
                return False
            if self.is_healthy(timeout_sec=1.5):
                return True
            time.sleep(0.75)
        self.stop()
        return False

    def generate(
        self,
        system_prompt: str,
        user_prompt: str,
        max_new_tokens: int = 512,
        temperature: float = 0.0,
        timeout_sec: float = 240.0,
    ) -> Optional[LocalLLMGeneration]:
        if not self.start():
            return None
        url = f"http://127.0.0.1:{self.port}/v1/chat/completions"
        body = json.dumps(
            {
                "model": "qwen4-hyperstream",
                "messages": [
                    {"role": "system", "content": system_prompt},
                    {"role": "user", "content": user_prompt},
                ],
                "temperature": float(temperature),
                "max_tokens": int(max_new_tokens),
                "keep_session": False,
            }
        ).encode("utf-8")
        req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"}, method="POST")
        t0 = time.perf_counter()
        try:
            with _LOOPBACK_NO_PROXY_OPENER.open(req, timeout=timeout_sec) as resp:
                payload = json.loads(resp.read().decode("utf-8"))
        except Exception:
            return None
        dt = time.perf_counter() - t0
        text = str(payload["choices"][0]["message"]["content"])
        usage = payload.get("usage", {})
        return LocalLLMGeneration(
            text=text,
            backend="tier1_coder7b_gguf_hyperstream" if self.use_coder7b_gguf else "tier2_qwen4_35b_hyperstream",
            model_name="Qwen2.5-Coder-7B-Instruct-Q4_K_M" if self.use_coder7b_gguf else "Qwen4-35B-A3B-FP8",
            adapter_loaded=False,
            adapter_sha256=None,
            latency_s=round(dt, 4),
            prompt_tokens=int(usage.get("prompt_tokens", 0)),
            completion_tokens=int(usage.get("completion_tokens", 0)),
            peak_vram_mib=5100.0 if self.use_coder7b_gguf else 13900.0,
            response_sha256=hashlib.sha256(text.encode("utf-8")).hexdigest(),
        )

    def stop(self) -> None:
        if self._proc is not None:
            if self._proc.poll() is None:
                self._proc.terminate()
                try:
                    self._proc.wait(timeout=10.0)
                except subprocess.TimeoutExpired:
                    self._proc.kill()
            self._proc = None
        if self.governor is not None and self._lease_held:
            self.governor.release_lease(self.holder_id)
            self._lease_held = False
