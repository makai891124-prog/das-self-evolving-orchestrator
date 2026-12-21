"""Phase 12 / Cycle 3 tests: streaming liveness, AtomicBudgetLedger, export guard, np.bool_, and provenance."""

from __future__ import annotations

import hashlib
import json
import sys
import threading
import unittest
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from orchestrator.cev_v2_skyline_engine import CEVv2Config
from orchestrator.oma_guard_harness import detect_namespace_shadowing
from orchestrator.streaming_wavefront_executor import (
    AtomicBudgetLedger,
    build_100node_multicone_dag,
    demonstrate_posthoc_vs_atomic_budget,
    run_phase12_streaming_benchmark,
    simulate_streaming_wavefront_liveness,
)
from orchestrator.wavefront_skyline_scheduler import naive_lex_topo_pack, wavefront_skyline_pack


class TestPhase12StreamingAndGuards(unittest.TestCase):
    def test_atomic_budget_ledger_invariant_and_validation(self) -> None:
        ledger = AtomicBudgetLedger(budget=10)
        self.assertTrue(ledger.reserve("a", 6))
        self.assertFalse(ledger.reserve("b", 5))
        self.assertTrue(ledger.reserve("c", 4))
        ledger.settle("a", 4)
        self.assertEqual(ledger.snapshot()["available"], 2)
        ledger.release("c")
        self.assertEqual(ledger.snapshot()["available"], 6)
        self.assertEqual(ledger.snapshot()["spent"], 4)
        with self.assertRaises(ValueError):
            ledger.reserve("bad_bool", True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            ledger.reserve("bad_neg", -1)
        with self.assertRaises(ValueError):
            ledger.reserve("a", 1)  # duplicate id
        with self.assertRaises(KeyError):
            ledger.settle("a", 1)  # already settled
        with self.assertRaises(ValueError):
            AtomicBudgetLedger(budget=True)  # type: ignore[arg-type]

        # Concurrent 20-thread overshoot stress
        c_ledger = AtomicBudgetLedger(budget=50)
        def _run(i: int) -> None:
            if c_ledger.reserve(f"t{i}", 11):
                c_ledger.settle(f"t{i}", 10)
        ts = [threading.Thread(target=_run, args=(i,)) for i in range(20)]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        snap = c_ledger.snapshot()
        self.assertLessEqual(snap["spent"] + snap["reserved"], 50)
        self.assertEqual(snap["reserved"], 0)

        demo = demonstrate_posthoc_vs_atomic_budget()
        self.assertTrue(demo["posthoc_overshot_budget"])
        self.assertTrue(demo["atomic_invariant_preserved"])

    def test_streaming_wavefront_liveness_100nodes(self) -> None:
        deps, sizes = build_100node_multicone_dag()
        self.assertEqual(len(deps), 100)
        wf_pack = wavefront_skyline_pack(deps, sizes, max_chunk_bytes=12000)
        nv_pack = naive_lex_topo_pack(deps, sizes, max_chunk_bytes=12000)
        wf_res = simulate_streaming_wavefront_liveness(deps, sizes, wf_pack)
        nv_res = simulate_streaming_wavefront_liveness(deps, sizes, nv_pack)
        for r in (wf_res, nv_res):
            self.assertTrue(r["zero_residual_leak"])
            self.assertEqual(r["total_loaded_bytes"], r["total_dag_bytes"])
            self.assertLess(r["peak_resident_bytes"], r["total_dag_bytes"])
            self.assertEqual(r["eviction_events"], r["chunk_count"])

        # Saved benchmark JSON hash check
        bench_p = ROOT / "results" / "phase12_streaming_wavefront_benchmark.json"
        self.assertTrue(bench_p.exists())
        bdata = json.loads(bench_p.read_text(encoding="utf-8"))
        saved_sha = bdata.pop("receipt_sha256")
        self.assertEqual(hashlib.sha256(json.dumps(bdata, sort_keys=True).encode("utf-8")).hexdigest(), saved_sha)

    def test_oma_guard_export_alias_tracking(self) -> None:
        spoof = "namespace Evil\n  export Other (target_thm)\nend Evil\n"
        res = detect_namespace_shadowing(spoof, ["Pkg.target_thm"])
        self.assertFalse(res["clean"])
        self.assertIn("export", res["forbidden_hits"])
        self.assertEqual(len(res["export_hits"]), 1)
        self.assertEqual(res["export_hits"][0]["via"], "export")

        # Hardened main policy keeps `export` fail-closed while preserving non-shadowing export_hits diagnostics
        safe = "namespace Good\n  export Helper (harmless_fn)\nend Good\n"
        res_ok = detect_namespace_shadowing(safe, ["Pkg.target_thm"])
        self.assertFalse(res_ok["clean"])
        self.assertIn("export", res_ok["forbidden_hits"])
        self.assertEqual(res_ok["export_hits"], [])

    def test_cev_v2_rejects_numpy_bool(self) -> None:
        with self.assertRaises(ValueError):
            CEVv2Config(points_weight=np.bool_(False))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            CEVv2Config(points_weight=np.bool_(True))  # type: ignore[arg-type]
        cfg = CEVv2Config(points_weight=0.0)
        self.assertEqual(cfg.points_weight, 0.0)

    def test_phase12_provenance_jsons_sha256(self) -> None:
        for fn in (
            "phase12_mathpy_scope_reconciliation.json",
            "phase12_cycle3_11repo_deep_harvest.json",
        ):
            p = ROOT / "results" / fn
            self.assertTrue(p.exists(), f"Missing {fn}")
            d = json.loads(p.read_text(encoding="utf-8"))
            sha = d.pop("receipt_sha256")
            self.assertEqual(hashlib.sha256(json.dumps(d, sort_keys=True).encode("utf-8")).hexdigest(), sha)

    def test_round1_adversarial_oma_guard_and_streaming_regressions(self) -> None:
        from orchestrator.oma_guard_harness import parse_nonce_guarded_axioms

        # 1. Block-comment token gluing must NOT bypass import/axiom/theorem/export/#eval
        for payload in (
            "import/-c-/Init.Data.List.Basic\n",
            "axiom/-c-/cheat : False\n",
            "theorem/-c-/DAS.target : True := trivial\n",
            "namespace DAS\nexport/-c-/Nat (add)\nend DAS\n",
            "#eval/-c-/IO.println \"SPOOF\"\n",
            "open IO\n#eval println \"SPOOF\"\n",
            "namespace DAS\nexport«Nat» (target)\nend DAS\n",
            "namespace DAS\nexport Foo («a)b» target)\nend DAS\n",
            "namespace DAS\nexport Foo («a b»)\nend DAS\n",
            "namespace DAS\nexport Foo («end»)\ntheorem target : True := trivial\nend DAS\n",
            "namespace A.B\nend B\ntheorem target : True := trivial\n",
            "namespace DAS\ninductive X | target\nend DAS\n",
            "namespace DAS\nstructure S where\n  target : Nat\nend DAS\n",
        ):
            tgt = (
                "A.target"
                if "namespace A.B" in payload
                else (
                    "DAS.a b"
                    if "«a b»" in payload
                    else ("DAS.add" if "Nat (add)" in payload else "DAS.target")
                )
            )
            res = detect_namespace_shadowing(payload, [tgt])
            self.assertFalse(res["clean"], f"Bypass NOT blocked: {payload!r} -> {res}")

        # 2. Multi-line wrapped `#print axioms` & unexpected target rejection
        nonce = "N_TEST"
        wrapped = (
            f"{nonce}\n"
            "'DAS.t1' depends on axioms: [\n"
            "  propext,\n"
            "  Classical.choice,\n"
            "  Quot.sound]\n"
        )
        p_ok = parse_nonce_guarded_axioms(wrapped, nonce, ["DAS.t1"], require_zero_axioms=False)
        self.assertTrue(p_ok["passed"], f"Multi-line axioms failed: {p_ok}")
        p_empty = parse_nonce_guarded_axioms(f"{nonce}\n", nonce, [])
        self.assertFalse(p_empty["passed"])
        p_extra = parse_nonce_guarded_axioms(
            f"{nonce}\n'DAS.t1' does not depend on any axioms\n'DAS.extra' does not depend on any axioms\n",
            nonce,
            ["DAS.t1"],
        )
        self.assertFalse(p_extra["passed"])
        self.assertEqual(p_extra["unexpected_targets"], ["DAS.extra"])

        # 3. AtomicBudgetLedger deep-copy audit_log & int-subclass rejection & whitespace token
        class SneakyInt(int):
            def __lt__(self, other: object) -> bool:
                return False

        led = AtomicBudgetLedger(budget=5)
        self.assertTrue(led.reserve("k1", 3))
        log = led.audit_log()
        log[0]["cost"] = 999
        self.assertEqual(led.audit_log()[0]["cost"], 3)
        with self.assertRaises(ValueError):
            led.reserve("k2", SneakyInt(-100))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            led.reserve("   ", 1)

        # 4. Streaming validator rejects bool sizes & ghost nodes
        with self.assertRaises(ValueError):
            simulate_streaming_wavefront_liveness({"a": []}, {"a": True}, {"chunks": [["a"]]})  # type: ignore[dict-item]
        with self.assertRaises(ValueError):
            simulate_streaming_wavefront_liveness({"a": []}, {"a": 10}, {"chunks": [["a", "ghost"]]})

        # 5. Deterministic barrier benchmark
        b1 = run_phase12_streaming_benchmark()
        b2 = run_phase12_streaming_benchmark()
        self.assertEqual(b1["receipt_sha256"], b2["receipt_sha256"])
        self.assertEqual(b1["atomic_budget_20thread_stress"]["admitted_count"], 6)
        self.assertEqual(b1["atomic_budget_20thread_stress"]["final_snapshot"]["spent"], 72)

        # 6. CEVv2Config subclass/bool/overflow guards
        class SneakyFloat(float):
            def __float__(self) -> float:
                return 0.0

        with self.assertRaises(ValueError):
            CEVv2Config(points_weight=SneakyFloat(1.0))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            CEVv2Config(points_weight=10 ** 400)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            CEVv2Config(wall_kernel_sigma=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            CEVv2Config(wall_kernel_weight=np.bool_(False))  # type: ignore[arg-type]

        # 7. Round 2 OMA guard bypasses: guillemet comment/string smuggling, inductive latch,
        #    structure/class default-only & same-col fields, eprintln/dbgTrace, dup expected_targets
        for r2_payload, r2_tgt in (
            ('def «/-» : Nat := 1\naxiom cheat : False\n#eval IO.println "PWNED"\ntheorem DAS.target : False := cheat\ndef «-/» : Nat := 1\n', "DAS.target"),
            ('def «"» : Nat := 1\naxiom cheat : False\n#eval IO.println "PWNED"\ntheorem DAS.target : False := cheat\ndef «" » : Nat := 1\n', "DAS.target"),
            ('def «/-» : Nat := 1\ntheorem DAS.target : False := by sorry\ndef «-/» : Nat := 1\n', "DAS.target"),
            ('def «"» : Nat := 1\nunsafe def evil : Nat := 1\ndef «" » : Nat := 1\n', "DAS.target"),
            ('theorem «foo /-» : True := trivial\naxiom cheat : False\ntheorem «-/» : True := trivial\n', "DAS.target"),
            ('namespace DAS\ninductive X (h : ∀ n : Nat, n = n := fun _ => rfl) where\n  | target : X\nend DAS\n', "DAS.X.target"),
            ('namespace DAS\ninductive X where\n  | a (x : Nat) (h : x = 0 := by rfl) : X\n  | target : X\nend DAS\n', "DAS.X.target"),
            ('namespace DAS\ninductive X where\n  | a : (match 0 with | 0 => Nat | _ => Nat) → X\n  | target : X\nend DAS\n', "DAS.X.target"),
            ('namespace DAS\nstructure S where\n  target := 1\nend DAS\n', "DAS.S.target"),
            ('namespace DAS\nclass C where\n  target := 1\nend DAS\n', "DAS.C.target"),
            ('namespace DAS\nstructure S where\ntarget : Nat\nend DAS\n', "DAS.S.target"),
            ('open IO\ndef x := eprintln "hi"\n', "DAS.target"),
            ('def x := dbgTrace "SPOOF" (fun _ => 1)\n', "DAS.target"),
            ('namespace DAS\nstructure S where\n  a : Nat := (open Nat in 0)\n  target : Nat\nend DAS\n', "DAS.S.target"),
            ('namespace DAS\nstructure S where\n  a : Nat := open Nat in 0\n  target : Nat\nend DAS\n', "DAS.S.target"),
            ('namespace DAS\ninductive X where\n  | a : (open Nat in Nat) → X\n  | target : X\nend DAS\n', "DAS.X.target"),
        ):
            r2_res = detect_namespace_shadowing(r2_payload, [r2_tgt])
            self.assertFalse(r2_res["clean"], f"Round 2 bypass NOT blocked: {r2_payload!r} -> {r2_res}")

        p_dup = parse_nonce_guarded_axioms(
            f"{nonce}\n'DAS.t1' does not depend on any axioms\n",
            nonce,
            ["DAS.t1", "DAS.t1"],
        )
        self.assertFalse(p_dup["passed"])

    def test_r2_union_merge_oma_guard_cev_and_streaming_regressions(self) -> None:
        from orchestrator.oma_guard_harness import generate_nonce_audit_snippet, parse_nonce_guarded_axioms

        # 1. CEVv2Config rejects fake duck-typed numpy class, accepts genuine numpy real scalars, normalizes points_weight
        class FakeNumpyFloat64:
            __module__ = "numpy"
            __name__ = "float64"

            def __float__(self) -> float:
                return 0.0

        FakeNumpyFloat64.__name__ = "float64"
        with self.assertRaises(ValueError):
            CEVv2Config(points_weight=FakeNumpyFloat64())  # type: ignore[arg-type]
        cfg_np = CEVv2Config(points_weight=np.int64(0), wall_kernel_sigma=np.float32(0.3))
        self.assertIs(type(cfg_np.points_weight), float)
        self.assertEqual(cfg_np.points_weight, 0.0)
        self.assertIs(type(cfg_np.wall_kernel_sigma), float)

        # 2. OMA guard: prefix import modifiers, whitespace-collapsed dot paths, new forbidden/spoof tokens
        for bad_src in (
            "meta import Safe\n",
            "public import Safe\n",
            "all import Safe\n",
            "def x := IO . FS . writeFile \"a\" \"b\"\n",
            "def x := IO . println \"spoof\"\n",
            "def x := Lean . logError \"spoof\"\n",
            "def x : System . FilePath := \"a\"\n",
            "def x := Environment.add env d\n",
            "def x := Lean.Kernel.Environment.add env d\n",
            "def x := Lean.Elab.runFrontend \"\" {} \"\" \"\"\n",
            "def x := unsafeCast 0\n",
            "def x := lcProof\n",
            "def x := lcUnreachable\n",
            "def x := implementedBy foo\n",
            "def x := panic! \"boom\"\n",
            "partial def loop : Nat := loop\n",
            "def x := eprint \"spoof\"\n",
            "def x := IO.eprint \"spoof\"\n",
        ):
            r = detect_namespace_shadowing(bad_src, ["DAS.target"], allowed_imports=["Safe"])
            self.assertFalse(r["clean"], f"Union bypass NOT blocked: {bad_src!r} -> {r}")

        # 3. OMA guard: `target'`, >20-ns `open ... in`, `private/@[ext] structure`, grouped fields, binder non-FPs
        self.assertFalse(detect_namespace_shadowing("namespace DAS\ntheorem target' : True := trivial\nend DAS\n", ["DAS.target'"])["clean"])
        ns_25 = " ".join(f"N{i}" for i in range(25))
        self.assertFalse(
            detect_namespace_shadowing(
                f"namespace DAS\nstructure S where\n  a : Nat := open {ns_25} in 0\n  target : Nat\nend DAS\n",
                ["DAS.S.target"],
            )["clean"]
        )
        for struct_hit in (
            "namespace DAS\nprivate structure S where\n  target : Nat\nend DAS\n",
            "namespace DAS\n@[ext] structure S where\n  target : Nat\nend DAS\n",
            "namespace DAS\nstructure S where\n  (target mid last : Nat)\nend DAS\n",
            "namespace DAS\nstructure S where\n  {target mid : Nat}\nend DAS\n",
            "namespace DAS\nstructure S where\n  target mid : Nat\nend DAS\n",
        ):
            for tgt in (("DAS.S.target", "DAS.S.mid", "DAS.S.last") if "last" in struct_hit else (("DAS.S.target", "DAS.S.mid") if "mid" in struct_hit else ("DAS.S.target",))):
                self.assertFalse(
                    detect_namespace_shadowing(struct_hit, [tgt])["clean"],
                    f"Struct field {tgt} missed in: {struct_hit!r}",
                )

        # Binder/header non-false-positives must stay CLEAN
        for struct_ok in (
            "namespace DAS\nstructure S (target : Nat) where\n  ok : Nat\nend DAS\n",
            "namespace DAS\nstructure S where\n  ok : (target : Nat) → Nat\nend DAS\n",
            "namespace DAS\nstructure S where\n  ok : Nat := fun (target : Nat) => target\nend DAS\n",
            "namespace DAS\nstructure S where\n  ok : Nat := let target := 1; target\nend DAS\n",
            "namespace DAS\nstructure S where\n  ok : Nat\nopen Nat\nexample : True := trivial\nend DAS\n",
        ):
            r_ok = detect_namespace_shadowing(struct_ok, ["DAS.S.target"])
            self.assertTrue(r_ok["clean"], f"False positive on benign structure: {struct_ok!r} -> {r_ok}")

        # 4. Nonce snippet allows primed theorem names; standalone CR rejected; origin/main protections preserved
        snip_p = generate_nonce_audit_snippet(["DAS.foo'"])
        self.assertIn("#print axioms _root_.DAS.foo'", snip_p["snippet"])
        with self.assertRaises(ValueError):
            generate_nonce_audit_snippet(["_root_.DAS.bad"], nonce="BAD\nNONCE")
        with self.assertRaises(ValueError):
            detect_namespace_shadowing("theorem x : True := trivial\n", [], allowed_imports=["Cand"])
        self.assertFalse(parse_nonce_guarded_axioms("N\r'DAS.t1' does not depend on any axioms", "N", ["DAS.t1"])["passed"])
        self.assertFalse(parse_nonce_guarded_axioms("N\u2028'DAS.t1' does not depend on any axioms", "N", ["DAS.t1"])["passed"])

        # 5. Streaming executor: 1,005-node chain+tip (no RecursionError), invalid chunks, release op, max_history, live receipt match
        chain_deps = {f"n{i}": [f"n{i - 1}"] if i > 0 else [] for i in range(1004)}
        chain_deps["tip"] = ["n0", "n1003"]
        chain_sizes = {k: 1 for k in chain_deps}
        chain_chunks = [[f"n{i}"] for i in range(1004)] + [["tip"]]
        chain_res = simulate_streaming_wavefront_liveness(chain_deps, chain_sizes, {"chunks": chain_chunks, "method": "deep"})
        self.assertTrue(chain_res["zero_residual_leak"])
        self.assertEqual(chain_res["minimal_hasse_chunk_edges"], 1004)  # tip->n0 is transitively redundant

        with self.assertRaises(ValueError):
            simulate_streaming_wavefront_liveness({"a": [], "b": []}, {"a": 1, "b": 1}, {"chunks": ["ab"]})
        with self.assertRaises(ValueError):
            simulate_streaming_wavefront_liveness({"a": []}, {"a": 1}, {"chunks": [[], ["a"]]})
        with self.assertRaises(ValueError):
            run_phase12_streaming_benchmark(max_chunk_bytes=True)  # type: ignore[arg-type]
        zero_res = simulate_streaming_wavefront_liveness({}, {}, {"chunks": []})
        self.assertEqual(zero_res["peak_ram_saving_pct"], 0.0)

        led_rel = AtomicBudgetLedger(budget=10, max_history=2)
        self.assertTrue(led_rel.reserve("r1", 4))
        led_rel.release("r1")
        self.assertEqual(led_rel.audit_log()[-1]["op"], "release")
        self.assertTrue(led_rel.reserve("r2", 3))
        self.assertEqual(len(led_rel.audit_log()), 2)
        with self.assertRaises(ValueError):
            led_rel.reserve(" padded ", 1)

        # Live benchmark must match saved phase12_streaming_wavefront_benchmark.json SHA-256 bit-for-bit
        live_bench = run_phase12_streaming_benchmark()
        saved_bench = json.loads((ROOT / "results" / "phase12_streaming_wavefront_benchmark.json").read_text(encoding="utf-8"))
        self.assertEqual(live_bench["receipt_sha256"], saved_bench["receipt_sha256"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
