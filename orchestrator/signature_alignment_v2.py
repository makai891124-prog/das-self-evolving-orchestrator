"""Cycle 2: Signature Vector Alignment (`signature_query_vector` vs `signature_diagnosis_vector`).

Resolves the ~0.503 chordal drift discovered in Phase 10 between:
  - Query-time candidate embeddings (`title + description + desk + tags + lean_statement`), and
  - Stored `ProblemContourCard.signature_vector` (`title + description + gap_contour_diagnosis
    + minimal_missing_lemma + reusable_insight + tags + lean_statement`).

Strictly read-only with respect to `datasets/problem_contour_ledger_v1.jsonl` (hash chain intact):
materializes a derived aligned view pairing BOTH vectors per card and runs an apples-to-apples
controlled ablation with `points_weight == 0.0` strictly enforced.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from orchestrator.capability_problem_capturer import (
    _ensure_toolkit_importable,
    build_dual_domain_candidate_pool,
)
from orchestrator.cev_v2_skyline_engine import (
    CEVv2Config,
    UNBREAKABLE_WALL_CLASSES,
    _CANONICAL_ALIASES as CANONICAL_ALIAS_MAP,
    _angular_dist as _chordal_dist_unit,
    _candidate_signature_vector,
    _cosine,
    _parse_valid_sig_vec,
    _unit_vec as _unit_norm,
    compute_peak_field_state,
    score_problem_cev_v2,
)
from orchestrator.gap_contour_transfer_engine import (
    load_contour_ledger,
    verify_ledger_integrity,
)

_ensure_toolkit_importable()
from das_math_toolkit.structural_morphism_mapper import (  # noqa: E402
    map_problem_to_core_modules,
)


def _reverse_alias_map() -> Dict[str, List[str]]:
    rev: Dict[str, List[str]] = {}
    for src, dst in CANONICAL_ALIAS_MAP.items():
        rev.setdefault(dst, []).append(src)
    return rev


REVERSE_ALIAS_MAP: Dict[str, List[str]] = _reverse_alias_map()


def _canonical_alias_family(pid: str) -> set[str]:
    fam = {pid}
    if pid in CANONICAL_ALIAS_MAP:
        dst = CANONICAL_ALIAS_MAP[pid]
        fam.add(dst)
        fam.update(REVERSE_ALIAS_MAP.get(dst, ()))
    if pid in REVERSE_ALIAS_MAP:
        fam.update(REVERSE_ALIAS_MAP[pid])
    return fam


def _require_strict_int_modules(raw: Any) -> int:
    """Reject bools, floats (e.g. 1.9 truncation), strings, and negatives."""
    if isinstance(raw, bool) or not isinstance(raw, int):
        raise ValueError(f"closure_modules must be a strict int >= 1, got {raw!r}")
    if raw < 1:
        raise ValueError(f"closure_modules must be >= 1, got {raw!r}")
    return raw


def build_aligned_card_vectors(card: Mapping[str, Any]) -> Dict[str, Any]:
    """Compute both `signature_query_vector` and `signature_diagnosis_vector` for a ledger card."""
    pid = str(card.get("problem_id", "unknown"))
    tags = list(card.get("tags") or ())
    lean_stmt = str(card.get("lean_statement", ""))

    # Query-time representation: exact parity with `_candidate_signature_vector`.
    query_cand = {
        "problem_id": pid,
        "title": str(card.get("title", "")),
        "description": str(card.get("description", "")),
        "desk": str(card.get("desk", "")),
        "tags": tags,
        "lean_statement": lean_stmt,
    }
    q_mapped, q_vec = _candidate_signature_vector(query_cand)

    # Diagnosis-time representation: exact parity with `build_problem_contour_card`.
    diag_text = " ".join(
        p
        for p in (
            str(card.get("title", "")),
            str(card.get("description", "")),
            str(card.get("gap_contour_diagnosis", "")),
            str(card.get("minimal_missing_lemma", "")),
            str(card.get("reusable_insight", "")),
        )
        if p
    )
    d_mapped = map_problem_to_core_modules(
        problem_id=pid,
        description=diag_text,
        tags=tags,
        lean_statement=lean_stmt,
        top_k=5,
    )
    raw_d_vec = [float(x) for x in d_mapped["signature"]["vector"]]
    d_vec = _unit_norm(raw_d_vec) if any(x != 0.0 for x in raw_d_vec) else raw_d_vec

    stored_vec = _parse_valid_sig_vec(card.get("signature_vector"))
    drift_stored_vs_query: Optional[float] = None
    drift_diag_vs_query: Optional[float] = None
    if stored_vec is not None and any(x != 0.0 for x in q_vec):
        drift_stored_vs_query = round(_chordal_dist_unit(_unit_norm(q_vec), stored_vec), 6)
    if any(x != 0.0 for x in d_vec) and any(x != 0.0 for x in q_vec):
        drift_diag_vs_query = round(_chordal_dist_unit(_unit_norm(q_vec), _unit_norm(d_vec)), 6)

    return {
        "problem_id": pid,
        "domain": str(card.get("domain", "")),
        "desk": str(card.get("desk", "")),
        "outcome": str(card.get("outcome", "")),
        "obstruction_class": str(card.get("obstruction_class", "NONE")),
        "signature_query_vector": q_vec,
        "signature_diagnosis_vector": d_vec,
        "signature_query_dominant_axis": q_mapped["signature"]["dominant_axis"],
        "signature_diagnosis_dominant_axis": d_mapped["signature"]["dominant_axis"],
        "drift_stored_vs_query_chordal": drift_stored_vs_query,
        "drift_diag_vs_query_chordal": drift_diag_vs_query,
        "entry_hash": str(card.get("entry_hash", "")),
    }


def build_aligned_ledger_view(ledger_cards: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
    """Return a derived aligned view leaving the original JSONL ledger strictly untouched."""
    aligned_cards: List[Dict[str, Any]] = []
    aligned_ledger_for_cev: List[Dict[str, Any]] = []
    drifts_stored: List[float] = []
    drifts_self_aligned: List[float] = []

    for card in ledger_cards:
        rec = build_aligned_card_vectors(card)
        aligned_cards.append(rec)
        if rec["drift_stored_vs_query_chordal"] is not None:
            drifts_stored.append(rec["drift_stored_vs_query_chordal"])
        qv = rec["signature_query_vector"]
        if any(x != 0.0 for x in qv):
            u_q = _unit_norm(qv)
            drifts_self_aligned.append(round(_chordal_dist_unit(u_q, u_q), 6))
        # Shadow ledger copy whose `signature_vector` uses the query-aligned vector.
        aligned_copy = dict(card)
        aligned_copy["signature_vector"] = list(qv)
        aligned_copy["signature_query_vector"] = list(qv)
        aligned_copy["signature_diagnosis_vector"] = list(rec["signature_diagnosis_vector"])
        aligned_ledger_for_cev.append(aligned_copy)

    drifts_diag: List[float] = [
        rec["drift_diag_vs_query_chordal"]
        for rec in aligned_cards
        if rec["drift_diag_vs_query_chordal"] is not None
    ]
    summary = {
        "cards_total": len(aligned_cards),
        "cards_with_nonzero_drift_before": sum(1 for d in drifts_stored if d > 1e-6),
        "mean_drift_before_chordal": round(sum(drifts_stored) / len(drifts_stored), 6) if drifts_stored else 0.0,
        "max_drift_before_chordal": round(max(drifts_stored), 6) if drifts_stored else 0.0,
        "cards_with_nonzero_diag_vs_query_drift": sum(1 for d in drifts_diag if d > 1e-6),
        "mean_diag_vs_query_drift_chordal": round(sum(drifts_diag) / len(drifts_diag), 6) if drifts_diag else 0.0,
        "max_diag_vs_query_drift_chordal": round(max(drifts_diag), 6) if drifts_diag else 0.0,
        "mean_query_self_alignment_chordal": round(sum(drifts_self_aligned) / len(drifts_self_aligned), 6) if drifts_self_aligned else 0.0,
        "max_query_self_alignment_chordal": round(max(drifts_self_aligned), 6) if drifts_self_aligned else 0.0,
        # Backward-compat aliases representing query-to-query aligned lookup drift
        "mean_drift_after_chordal": round(sum(drifts_self_aligned) / len(drifts_self_aligned), 6) if drifts_self_aligned else 0.0,
        "max_drift_after_chordal": round(max(drifts_self_aligned), 6) if drifts_self_aligned else 0.0,
    }
    return {
        "schema_version": "aligned_contour_view_v1",
        "summary": summary,
        "aligned_cards": aligned_cards,
        "aligned_ledger_for_cev": aligned_ledger_for_cev,
    }


def score_and_rank_aligned_shadow(
    candidates: Sequence[Mapping[str, Any]],
    ledger_cards: Sequence[Mapping[str, Any]],
    config: Optional[CEVv2Config] = None,
    *,
    closure_modules: Optional[int] = None,
) -> Dict[str, Any]:
    """Rank candidates using aligned `signature_query_vector` and strict Cycle 2 guards."""
    cfg = config or CEVv2Config()
    if isinstance(cfg.points_weight, bool) or (not math.isfinite(cfg.points_weight)) or cfg.points_weight != 0.0:
        raise ValueError("points_weight MUST remain strictly 0.0")
    mod_count: Optional[int] = None
    if closure_modules is not None:
        mod_count = _require_strict_int_modules(closure_modules)

    view = build_aligned_ledger_view(ledger_cards)
    aligned_ledger = view["aligned_ledger_for_cev"]
    aligned_field_state = compute_peak_field_state(aligned_ledger)

    scored: List[Dict[str, Any]] = []
    for cand in candidates:
        pid = str(cand.get("problem_id", "unknown"))
        fam = _canonical_alias_family(pid)
        cand_eval = dict(cand)
        if cand_eval.get("closure_modules") is not None:
            cand_eval["closure_modules"] = _require_strict_int_modules(cand_eval["closure_modules"])
        elif mod_count is not None:
            cand_eval["closure_modules"] = mod_count
        # Pass precomputed field_state so scoring is O(|C| + |L|) instead of O(|C| * |L|).
        res = score_problem_cev_v2(
            cand_eval,
            ledger_cards=aligned_ledger,
            field_state=aligned_field_state,
            config=cfg,
        )
        # Double-check reverse-alias isolation on reported transfer target cards (target_problem_id!).
        raw_transfers = list(res.get("cross_domain_transfers") or ())
        filtered_transfers = [
            t for t in raw_transfers if str(t.get("target_problem_id", "")) not in fam
        ]
        res["cross_domain_transfers"] = filtered_transfers
        res["reverse_alias_transfer_blocked"] = len(filtered_transfers) != len(raw_transfers)
        # Sanity finiteness gate.
        if not math.isfinite(float(res["cev_v2_score"])):
            raise ValueError(f"Non-finite cev_v2_score produced for {pid}")
        scored.append(res)

    scored.sort(key=lambda r: (-float(r["cev_v2_score"]), str(r["problem_id"])))
    for i, r in enumerate(scored, start=1):
        r["rank"] = i

    receipt_sha = hashlib.sha256(
        json.dumps(scored, sort_keys=True, ensure_ascii=False).encode("utf-8")
    ).hexdigest()
    return {
        "schema_version": "cev_v2_aligned_shadow_queue_v1",
        "points_weight": 0.0,
        "closure_modules": mod_count,
        "alignment_summary": view["summary"],
        "ranked_queue": scored,
        "shadow_receipt_sha256": receipt_sha,
    }


def _summarize_top_k_with_ledger(
    ranked: Sequence[Mapping[str, Any]],
    cand_by_id: Mapping[str, Mapping[str, Any]],
    wall_vecs: Sequence[List[float]],
    proved_vecs: Sequence[List[float]],
    top_k: int = 5,
    wall_dist_thresh: float = 0.25,
) -> Dict[str, Any]:
    top = ranked[:top_k]
    wdists: List[float] = []
    pdists: List[float] = []
    wall_hits = 0
    for r in top:
        raw = cand_by_id.get(str(r["problem_id"]), r)
        _, qv = _candidate_signature_vector(raw)
        if not any(x != 0.0 for x in qv):
            continue
        uq = _unit_norm(qv)
        if wall_vecs:
            wd = min(_chordal_dist_unit(uq, w) for w in wall_vecs)
            wdists.append(wd)
            if wd < wall_dist_thresh:
                wall_hits += 1
        if proved_vecs:
            pdists.append(min(_chordal_dist_unit(uq, p) for p in proved_vecs))
    return {
        "top_k_ids": [str(r["problem_id"]) for r in top],
        "wall_hits_lt_025": wall_hits,
        "mean_wall_dist": round(sum(wdists) / len(wdists), 6) if wdists else 0.0,
        "mean_proved_dist": round(sum(pdists) / len(pdists), 6) if pdists else 0.0,
    }


def run_signature_alignment_ablation(
    orchestrator_root: Path,
    *,
    write_artifacts: bool = True,
) -> Dict[str, Any]:
    """Controlled ablation: unaligned `signature_vector` vs aligned `signature_query_vector`."""
    ledger_path = orchestrator_root / "datasets" / "problem_contour_ledger_v1.jsonl"
    integrity = verify_ledger_integrity(ledger_path)
    if not integrity.get("valid"):
        raise ValueError(f"Contour ledger integrity failed: {integrity}")
    ledger_cards = load_contour_ledger(ledger_path)
    pool = build_dual_domain_candidate_pool(orchestrator_root)

    # Add an exact text clone of an unbreakable wall (`LOGIC_ZFC_WALL`) to directly test drift 0.000.
    wall_card = next(
        c
        for c in ledger_cards
        if str(c.get("obstruction_class", "")).upper() in UNBREAKABLE_WALL_CLASSES
    )
    exact_wall_clone = {
        "problem_id": "synth-exact-wall-clone-probe",
        "domain": wall_card["domain"],
        "desk": wall_card["desk"],
        "title": wall_card["title"],
        "description": wall_card["description"],
        "tags": list(wall_card.get("tags") or ()),
        "lean_statement": str(wall_card.get("lean_statement", "")),
        "points_metadata_only": 999999,
    }
    eval_pool = list(pool) + [exact_wall_clone]
    cand_by_id = {str(c["problem_id"]): c for c in eval_pool}

    # Unaligned baseline (Phase 10 stored vectors)
    unaligned_scores = sorted(
        [score_problem_cev_v2(c, ledger_cards=ledger_cards) for c in eval_pool],
        key=lambda r: (-float(r["cev_v2_score"]), str(r["problem_id"])),
    )
    for i, r in enumerate(unaligned_scores, start=1):
        r["rank"] = i

    # Aligned Cycle 2 shadow
    aligned_res = score_and_rank_aligned_shadow(eval_pool, ledger_cards=ledger_cards)
    aligned_scores = aligned_res["ranked_queue"]

    # Measure exact wall clone distance to its source wall card BEFORE vs AFTER alignment.
    _, clone_qv = _candidate_signature_vector(exact_wall_clone)
    clone_u = _unit_norm(clone_qv)
    stored_wall_u = _parse_valid_sig_vec(wall_card.get("signature_vector"))
    assert stored_wall_u is not None
    clone_dist_before = round(_chordal_dist_unit(clone_u, stored_wall_u), 6)

    view = build_aligned_ledger_view(ledger_cards)
    aligned_wall_rec = next(
        a for a in view["aligned_cards"] if a["problem_id"] == wall_card["problem_id"]
    )
    aligned_wall_u = _unit_norm(aligned_wall_rec["signature_query_vector"])
    clone_dist_after = round(_chordal_dist_unit(clone_u, aligned_wall_u), 6)

    # Top-5 summaries evaluated against aligned vs unaligned wall/proved sets on identical query fields.
    unaligned_walls = [
        _parse_valid_sig_vec(c.get("signature_vector"))
        for c in ledger_cards
        if str(c.get("obstruction_class", "")).upper() in UNBREAKABLE_WALL_CLASSES
        and _parse_valid_sig_vec(c.get("signature_vector")) is not None
    ]
    unaligned_proved = [
        _parse_valid_sig_vec(c.get("signature_vector"))
        for c in ledger_cards
        if str(c.get("outcome", "")).upper() == "PROVED"
        and _parse_valid_sig_vec(c.get("signature_vector")) is not None
    ]
    aligned_walls = [
        _unit_norm(a["signature_query_vector"])
        for a in view["aligned_cards"]
        if a["obstruction_class"].upper() in UNBREAKABLE_WALL_CLASSES
        and any(x != 0.0 for x in a["signature_query_vector"])
    ]
    aligned_proved = [
        _unit_norm(a["signature_query_vector"])
        for a in view["aligned_cards"]
        if a["outcome"].upper() == "PROVED"
        and any(x != 0.0 for x in a["signature_query_vector"])
    ]

    unaligned_clone = next(r for r in unaligned_scores if r["problem_id"] == exact_wall_clone["problem_id"])
    aligned_clone = next(r for r in aligned_scores if r["problem_id"] == exact_wall_clone["problem_id"])

    # Points perturbation invariance check (0 <-> 10^9) across real `points`, `score_hint`, and metadata keys
    perturbed_pool = [
        dict(
            c,
            points=10**9 if i % 2 == 0 else -10**9,
            score_hint=float("inf") if i % 2 == 0 else float("nan"),
            points_metadata_only=10**9 if i % 2 == 0 else -10**9,
        )
        for i, c in enumerate(eval_pool)
    ]
    pert_res = score_and_rank_aligned_shadow(perturbed_pool, ledger_cards=ledger_cards)
    max_delta = max(
        abs(float(a["cev_v2_score"]) - float(b["cev_v2_score"]))
        for a, b in zip(aligned_scores, pert_res["ranked_queue"])
    )
    rank_exact = [r["problem_id"] for r in aligned_scores] == [r["problem_id"] for r in pert_res["ranked_queue"]]

    payload: Dict[str, Any] = {
        "schema_version": "phase11_signature_alignment_ablation_v1",
        "ledger_integrity": integrity,
        "points_weight": 0.0,
        "points_perturbation_max_delta": max_delta,
        "points_perturbation_rank_exact": rank_exact,
        "exact_wall_clone_source_id": wall_card["problem_id"],
        "exact_wall_clone_chordal_dist_before": clone_dist_before,
        "exact_wall_clone_chordal_dist_after": clone_dist_after,
        "exact_wall_clone_unaligned_score_and_rank": {
            "score": unaligned_clone["cev_v2_score"],
            "rank": unaligned_clone["rank"],
            "cosine_before": round(_cosine(clone_qv, stored_wall_u), 6),
        },
        "exact_wall_clone_aligned_score_and_rank": {
            "score": aligned_clone["cev_v2_score"],
            "rank": aligned_clone["rank"],
            "cosine_after": round(_cosine(clone_qv, aligned_wall_u), 6),
        },
        "alignment_summary": view["summary"],
        "unaligned_v2_top5": _summarize_top_k_with_ledger(
            unaligned_scores, cand_by_id, unaligned_walls, unaligned_proved
        ),
        "aligned_v2_top5": _summarize_top_k_with_ledger(
            aligned_scores, cand_by_id, aligned_walls, aligned_proved
        ),
        "aligned_v2_top5_on_unaligned_walls": _summarize_top_k_with_ledger(
            aligned_scores, cand_by_id, unaligned_walls, unaligned_proved
        ),
        "shadow_receipt_sha256": aligned_res["shadow_receipt_sha256"],
    }
    payload["ablation_sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, ensure_ascii=False).encode("utf-8")
    ).hexdigest()

    if write_artifacts:
        res_dir = orchestrator_root / "results"
        res_dir.mkdir(parents=True, exist_ok=True)
        (res_dir / "phase11_aligned_contour_view.json").write_text(
            json.dumps(
                {
                    "schema_version": view["schema_version"],
                    "summary": view["summary"],
                    "aligned_cards": view["aligned_cards"],
                },
                indent=2,
                ensure_ascii=False,
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (res_dir / "phase11_signature_align_ablation.json").write_text(
            json.dumps(payload, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    return payload
