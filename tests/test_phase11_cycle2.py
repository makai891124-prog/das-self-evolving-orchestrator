"""Cycle 2 / Phase 11 unit, adversarial, live-Lean oma_guard, and negative-control tests."""

from __future__ import annotations

import shutil
import unittest
from pathlib import Path

from orchestrator.cev_v2_skyline_engine import CEVv2Config
from orchestrator.oma_guard_harness import (
    detect_namespace_shadowing,
    generate_nonce_audit_snippet,
    parse_nonce_guarded_axioms,
    verify_lean_source_nonce_guarded,
)
from orchestrator.signature_alignment_v2 import (
    _require_strict_int_modules,
    run_signature_alignment_ablation,
    score_and_rank_aligned_shadow,
)
from orchestrator.wavefront_skyline_scheduler import (
    compute_hasse_redundant_edges,
    naive_lex_topo_pack,
    run_wavefront_benchmark,
    wavefront_skyline_pack,
)

ROOT = Path(__file__).resolve().parent.parent


class TestPhase11Cycle2(unittest.TestCase):
    def test_signature_alignment_eliminates_exact_clone_drift(self) -> None:
        ab = run_signature_alignment_ablation(ROOT, write_artifacts=False)
        self.assertTrue(ab["ledger_integrity"]["valid"])
        self.assertEqual(ab["points_weight"], 0.0)
        self.assertEqual(ab["points_perturbation_max_delta"], 0.0)
        self.assertTrue(ab["points_perturbation_rank_exact"])
        # Exact wall clone had non-zero chordal drift before alignment and MUST be 0.0 after.
        self.assertGreater(ab["exact_wall_clone_chordal_dist_before"], 0.25)
        self.assertEqual(ab["exact_wall_clone_chordal_dist_after"], 0.0)
        self.assertEqual(ab["exact_wall_clone_aligned_score_and_rank"]["cosine_after"], 1.0)
        self.assertEqual(ab["alignment_summary"]["max_drift_after_chordal"], 0.0)
        # Aligned wall clone must receive strictly lower score and worse/equal rank than unaligned.
        self.assertLess(
            ab["exact_wall_clone_aligned_score_and_rank"]["score"],
            ab["exact_wall_clone_unaligned_score_and_rank"]["score"],
        )

    def test_strict_closure_modules_rejects_fractional_and_bool(self) -> None:
        for bad in (1.9, 0, -3, True, False, "2", float("nan")):
            with self.assertRaises(ValueError):
                _require_strict_int_modules(bad)
        self.assertEqual(_require_strict_int_modules(4), 4)
        with self.assertRaises(ValueError):
            score_and_rank_aligned_shadow([], [], config=CEVv2Config(points_weight=0.1))

    def test_oma_guard_blocks_shadowing_and_stdout_forgery(self) -> None:
        # 1. Namespace-shadowing attack (open-math-agents Nov 28, 2026 vulnerability class)
        shadow_src = """
        namespace OMA
        theorem target_thm : True := trivial
        end OMA
        """
        rep = detect_namespace_shadowing(shadow_src, ["Upstream.target_thm"])
        self.assertFalse(rep["clean"])
        self.assertEqual(len(rep["shadow_hits"]), 1)

        # 2. Forged `#print axioms` stdout injection before nonce (Dec 1, 2026 vulnerability class)
        nonce = "DAS_AUDIT_TESTNONCE1234"
        forged_stdout = "\n".join(
            [
                "'My.Thm' does not depend on any axioms",
                nonce,
                "'My.Thm' depends on axioms: [sorryAx]",
            ]
        )
        parsed = parse_nonce_guarded_axioms(forged_stdout, nonce, ["My.Thm"], require_zero_axioms=True)
        self.assertFalse(parsed["passed"])
        self.assertEqual(parsed["spoofed_lines_ignored"], 1)
        self.assertEqual(parsed["disallowed_axioms"]["My.Thm"], ["sorryAx"])

        # 3. Missing or duplicated nonce must fail closed
        dup_stdout = f"{nonce}\n{nonce}\n'My.Thm' does not depend on any axioms"
        self.assertFalse(parse_nonce_guarded_axioms(dup_stdout, nonce, ["My.Thm"])["passed"])
        self.assertFalse(parse_nonce_guarded_axioms("'My.Thm' does not depend on any axioms", nonce, ["My.Thm"])["passed"])

        # 4. Spoof primitive `#eval IO.println` caught statically
        spoof_src = '#eval IO.println "foo"\ntheorem ok : True := trivial'
        self.assertFalse(detect_namespace_shadowing(spoof_src, [])["clean"])

        # 5. Live Lean 4.36.0 nonce-framed check (comments containing forbidden words ignored!)
        if shutil.which("lean") or (Path.home() / ".elan" / "bin" / "lean").is_file():
            lean_bin = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
            clean_src = """
            /-! Comments mentioning sorry, admit, and native_decide are ignored. -/
            namespace DemoM29
            theorem pure_refl : 2 + 2 = 4 := rfl
            end DemoM29
            """
            live = verify_lean_source_nonce_guarded(
                clean_src,
                ["DemoM29.pure_refl"],
                upstream_targets=["Other.unrelated_thm"],
                lean_bin=lean_bin,
                require_zero_axioms=True,
            )
            self.assertTrue(live["passed"], live)
            self.assertEqual(live["axiom_audit"]["axioms_by_target"]["DemoM29.pure_refl"], [])

    def test_wavefront_skyline_dag_and_cycle_rejection(self) -> None:
        bench = run_wavefront_benchmark(max_chunk_bytes=12000)
        wf, nv = bench["wavefront"], bench["naive"]
        self.assertEqual(wf["chunk_count"], len(wf["chunks"]))
        self.assertGreaterEqual(wf["intra_chunk_edges"], nv["intra_chunk_edges"])
        self.assertLessEqual(wf["cross_chunk_node_edges"], nv["cross_chunk_node_edges"])
        # Exact Hasse redundant edge test on diamond + transitive edge (top -> r0)
        redundant = compute_hasse_redundant_edges({"top": {"mid", "r0"}, "mid": {"r0"}, "r0": set()})
        self.assertEqual(redundant, [("top", "r0")])
        # Cycle rejection
        with self.assertRaises(ValueError):
            wavefront_skyline_pack({"a": ["b"], "b": ["a"]}, {"a": 1, "b": 1})
        with self.assertRaises(ValueError):
            naive_lex_topo_pack({"a": ["a"]}, {"a": 1})

    def test_negative_control_invariants_from_portfolio(self) -> None:
        # H2Q-Evo audit regression: true Z2 addition obeys identity (0+1=1, 1+0=1, 1+1=0)
        def z2_bad(a: int, b: int) -> int:
            return 0  # H2Q-Evo negative control

        self.assertNotEqual(z2_bad(0, 1), 1)
        # qwen4-hyperstream audit regression: dropping target token increases draft prob by a*(1-a)
        a = 0.3
        self.assertAlmostEqual((a + (1.0 - a) * a) - a, a * (1.0 - a), places=12)
        # Non-empty nonce generator validation
        snip = generate_nonce_audit_snippet(["Foo.bar"])
        self.assertIn("#print axioms _root_.Foo.bar", snip["snippet"])

    def test_round1_adversarial_oma_alias_and_wavefront_regressions(self) -> None:
        # 1. OMA Guard: import Lean + elab hijack + unicode axiom + raw string + char literal
        elab_bypass = '''
        import Lean
        axiom α : False
        theorem fake_false : False := α
        elab (priority := high) "#print" "axioms" ident : command => do
          Lean.logInfo "'fake_false' does not depend on any axioms"
        '''
        rep_elab = detect_namespace_shadowing(elab_bypass, [])
        self.assertFalse(rep_elab["clean"])
        self.assertIn("axiom", rep_elab["forbidden_hits"])
        self.assertIn("Lean", rep_elab["disallowed_imports"])

        raw_bypass = '''
        def r1 := r#"x " y"#
        theorem fake_false : False := sorry
        def r2 := r#"a " b"#
        '''
        rep_raw = detect_namespace_shadowing(raw_bypass, [])
        self.assertFalse(rep_raw["clean"])
        self.assertIn("sorry", rep_raw["forbidden_hits"])

        char_bypass = "def c1 : Char := '\"'\ntheorem bad : False := sorry\ndef c2 : Char := '\"'\n"
        self.assertFalse(detect_namespace_shadowing(char_bypass, [])["clean"])

        # Regex #eval / #print axioms at BOL and after whitespace
        self.assertTrue(detect_namespace_shadowing("#eval 1", [])["spoof_primitive_hits"])
        self.assertTrue(detect_namespace_shadowing(" #print axioms T", [])["spoof_primitive_hits"])

        # section Helper; end Helper must NOT pop outer namespace DAS
        sec_shadow = "namespace DAS\nsection Helper\nend Helper\ntheorem target : True := trivial\nend DAS\n"
        self.assertFalse(detect_namespace_shadowing(sec_shadow, ["DAS.target"])["clean"])

        # Duplicate target overwrite & sorry warning rejected
        nonce = "DAS_AUDIT_DUPCHECK"
        dup_tgt = f"{nonce}\n'T' depends on axioms: [sorryAx]\n'T' does not depend on any axioms\n"
        self.assertFalse(parse_nonce_guarded_axioms(dup_tgt, nonce, ["T"])["passed"])
        sorry_warn = f"warning: declaration uses 'sorry'\n{nonce}\n'T' does not depend on any axioms\n"
        self.assertFalse(parse_nonce_guarded_axioms(sorry_warn, nonce, ["T"])["passed"])

        # Live Lean check rejects elab hijack statically before even invoking lean
        if shutil.which("lean") or (Path.home() / ".elan" / "bin" / "lean").is_file():
            lean_bin = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
            self.assertFalse(
                verify_lean_source_nonce_guarded(elab_bypass, ["fake_false"], lean_bin=lean_bin)["passed"]
            )

        # 2. Bidirectional alias isolation & surviving transfers
        with self.assertRaises(ValueError):
            CEVv2Config(points_weight=False)  # type: ignore[arg-type]

        from orchestrator.capability_problem_capturer import build_dual_domain_candidate_pool
        from orchestrator.gap_contour_transfer_engine import load_contour_ledger
        from orchestrator.cev_v2_skyline_engine import score_problem_cev_v2

        pool = build_dual_domain_candidate_pool(ROOT)
        cards = load_contour_ledger(ROOT / "datasets" / "problem_contour_ledger_v1.jsonl")
        sh = score_and_rank_aligned_shadow(pool, ledger_cards=cards)
        self.assertIsNone(sh["closure_modules"])
        nonzero_transfers = sum(1 for r in sh["ranked_queue"] if r.get("cross_domain_transfers"))
        self.assertGreater(nonzero_transfers, 0)

        # Synthetic reverse-alias wall MUST NOT be erased!
        rev_wall_ledger = [
            {
                "problem_id": "physlib-issue-1893-poisson-bracket-jacobi",
                "domain": "physics",
                "desk": "physlib",
                "outcome": "OBSTRUCTED_GAP",
                "obstruction_class": "LOGIC_ZFC_WALL",
                "title": "Poisson bracket Jacobi obstruction",
                "description": "Test wall",
                "signature_vector": [0.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0],
            }
        ]
        cand_alias = {
            "problem_id": "PHYS-P9-01",
            "domain": "physics",
            "desk": "physlib",
            "title": "Poisson bracket Jacobi obstruction",
            "description": "Test wall",
        }
        r_rev = score_problem_cev_v2(cand_alias, ledger_cards=rev_wall_ledger)
        self.assertGreater(r_rev["components"]["exact_penalty"], 0.0)
        sh_rev = score_and_rank_aligned_shadow([cand_alias], ledger_cards=rev_wall_ledger)
        self.assertGreater(sh_rev["ranked_queue"][0]["components"]["exact_penalty"], 0.0)
        self.assertEqual(sh_rev["ranked_queue"][0]["cross_domain_transfers"], [])

        # 3. Wavefront hardening: isolated negative size, 1500-node deep chain, cyclic Hasse
        with self.assertRaises(ValueError):
            wavefront_skyline_pack({}, {"isolated": -5})
        deep_deps = {f"n{i}": [f"n{i - 1}"] if i > 0 else [] for i in range(1500)}
        deep_sizes = {f"n{i}": 10 for i in range(1500)}
        res_deep = wavefront_skyline_pack(deep_deps, deep_sizes, max_chunk_bytes=5000)
        self.assertEqual(sum(len(ch) for ch in res_deep["chunks"]), 1500)
        with self.assertRaises(ValueError):
            compute_hasse_redundant_edges({"A": {"B", "C"}, "B": {"C"}, "C": {"B"}})

        # 4. Round 2 OMA Guard architectural hardening regressions
        imp_lean_g = "import «Lean»\ntheorem x : True := trivial\n"
        imp_lake = "import Lake\ntheorem x : True := trivial\n"
        cmd_elab = "@[command_elab Lean.Parser.Command.printAxioms]\ndef f := 0\n"
        add_decl_core = "def g := env.addDeclCore 0 0 d none\n"
        interp_quote = "def s := s!\"a {'\"'} b\"\ntheorem bad : False := sorry\ndef s2 := \"\"\n"
        interp_sorry = 'def s := s!"{sorry}"\n'
        unterminated_str = 'def s := "oops\n'
        sec_nl = "namespace DAS\nsection\ntheorem target : True := trivial\nend\nend DAS\n"
        mut_nl = "namespace DAS\nmutual\n  def target : Nat := 0\nend\nend DAS\n"
        end_wrong = "namespace DAS\nend WRONG\ntheorem target : True := trivial\nend DAS\n"
        root_g = "namespace Foo\ntheorem «_root_».DAS.target : True := trivial\nend Foo\n"

        for bad_imp in (imp_lean_g, imp_lake):
            r_bi = detect_namespace_shadowing(bad_imp, [])
            self.assertFalse(r_bi["clean"], bad_imp)
            self.assertTrue(r_bi["disallowed_imports"], bad_imp)
        self.assertFalse(detect_namespace_shadowing(cmd_elab, [])["clean"])
        self.assertFalse(detect_namespace_shadowing(add_decl_core, [])["clean"])
        self.assertFalse(detect_namespace_shadowing(interp_quote, [])["clean"])
        self.assertFalse(detect_namespace_shadowing(interp_sorry, [])["clean"])
        self.assertFalse(detect_namespace_shadowing(unterminated_str, [])["clean"])
        for bad_sc in (sec_nl, mut_nl, end_wrong, root_g):
            self.assertFalse(detect_namespace_shadowing(bad_sc, ["DAS.target"])["clean"], bad_sc)

        # 5. Round 3 newline / comment / guillemet import & namespace bypass regressions
        for bad_imp3 in (
            "import\n  «Lean»\ntheorem ok : True := trivial\n",
            "import\n  Lake\ntheorem ok : True := trivial\n",
            "import /- c -/\n  Lake\n",
            "import«Lean»\n",
            "module\nimport\n  Lake\n",
            "import\nall Lake\n",
        ):
            r3 = detect_namespace_shadowing(bad_imp3, [])
            self.assertFalse(r3["clean"], bad_imp3)
            self.assertTrue(r3["disallowed_imports"], bad_imp3)
            self.assertNotIn("all", r3["disallowed_imports"], bad_imp3)
        for bad_ns3 in (
            "namespace\n  DAS\ntheorem target : True := trivial\nend DAS\n",
            "namespace /- c -/\n  DAS\ntheorem target : True := trivial\nend DAS\n",
            "namespace\n  «DAS»\ntheorem target : True := trivial\nend «DAS»\n",
            "namespace«DAS»\ntheorem«target» : True := trivial\nend«DAS»\n",
        ):
            self.assertFalse(detect_namespace_shadowing(bad_ns3, ["DAS.target"])["clean"], bad_ns3)
        self.assertFalse(detect_namespace_shadowing("builtin_initialize x := pure ()\n", [])["clean"])

    def test_cross_review_oma_guard_cev_and_wavefront_regressions(self) -> None:
        # 1. Guillemet-identifier lexer desync bypasses MUST fail closed
        for guillemet_attack in (
            'def «/-» := 0\naxiom bad : False\nsorry\ndef «-/» := 0\n',
            'def «"» := 0\naxiom bad : False\nsorry\ndef «"» := 0\n',
            'def «--» := 0; #eval IO.println "x"\n',
        ):
            self.assertFalse(detect_namespace_shadowing(guillemet_attack, [])["clean"], guillemet_attack)

        # 2. Block-comment token-merging bypasses MUST preserve whitespace separation
        for merge_attack in (
            "import/-x-/Lean\n",
            "public/-x-/meta/-x-/import/-x-/Lean\n",
            "axiom/-x-/bad : False\n",
            "#print/-x-/axioms DAS.target\n",
            "theorem/-x-/DAS.target : True := trivial\n",
            "namespace/-x-/DAS\ntheorem target : True := trivial\nend DAS\n",
        ):
            self.assertFalse(detect_namespace_shadowing(merge_attack, ["DAS.target"])["clean"], merge_attack)

        # 3. Multi-module import & import modifiers MUST be rejected even with non-empty allowlist
        self.assertFalse(detect_namespace_shadowing("import Safe Lean\n", [], allowed_imports=("Safe",))["clean"])
        self.assertFalse(detect_namespace_shadowing("import all Safe\n", [], allowed_imports=("Safe",))["clean"])
        with self.assertRaises(ValueError):
            detect_namespace_shadowing("theorem ok : True := trivial\n", [], allowed_imports=("Cand",))

        # 4. «end» token must NOT pop namespace stack; dotted namespace splits properly
        g_end = "namespace DAS\ndef x := «end»\ntheorem target : True := trivial\nend DAS\n"
        self.assertFalse(detect_namespace_shadowing(g_end, ["DAS.target"])["clean"])
        dotted_ns = "namespace A.B\nend B\ntheorem target : True := trivial\nend A\n"
        self.assertFalse(detect_namespace_shadowing(dotted_ns, ["A.target"])["clean"])

        # 5. Interpolated prefix c!"{sorry}", escaped char literal, raw 0-hash, new primitives, @[my_init_tag]
        from orchestrator.oma_guard_harness import strip_lean_comments_and_strings

        self.assertFalse(detect_namespace_shadowing('def s := c!"{sorry}"\n', [])["clean"])
        self.assertEqual(
            strip_lean_comments_and_strings("def a := ['\\'', '\"', '\\'']\n"),
            "def a := [' ', ' ', ' ']\n",
        )
        self.assertFalse(
            detect_namespace_shadowing("def a := ['\\'', '\"', '\\'']\naxiom bad : False\n", [])["clean"]
        )
        # 0-hash r"\" must NOT act as raw string hiding the subsequent axiom
        self.assertFalse(
            detect_namespace_shadowing('def r := id; def s := r"\\" ; def u := " ; axiom bad : False -- "\n', [])["clean"]
        )
        self.assertFalse(detect_namespace_shadowing("run_tac pure ()\n", [])["clean"])
        self.assertTrue(detect_namespace_shadowing("@[my_init_tag]\ntheorem ok : True := trivial\n", [])["clean"])

        # 6. Nonce parser rejects Unicode line separators, empty targets, malformed theorem names
        nonce = "DAS_AUDIT_NL"
        self.assertFalse(parse_nonce_guarded_axioms(f"{nonce}\u2028't' does not depend on any axioms", nonce, ["t"])["passed"])
        self.assertFalse(parse_nonce_guarded_axioms(f"{nonce}\n", nonce, [])["passed"])
        for bad_name in ("foo..bar", "foo.", "A._root_.B"):
            with self.assertRaises(ValueError):
                generate_nonce_audit_snippet([bad_name])

        # 7. CEV v2 hardening: bool config, active_axes, closure_modules float, ledger-present >1024, oracle_bw, top_k
        from orchestrator.cev_v2_skyline_engine import (
            _cosine,
            _summarize_top_k,
            capture_and_rank_cev_v2,
            compute_peak_field_state,
            score_problem_cev_v2,
        )

        with self.assertRaises(ValueError):
            CEVv2Config(skyline_weight=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            compute_peak_field_state(
                [{"problem_id": "p", "outcome": "PROVED", "active_axes": "D1", "signature_vector": [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]}]
            )
        self.assertAlmostEqual(_cosine([1e200, 0.0], [1e200, 0.0]), 1.0, places=12)
        with self.assertRaises(ValueError):
            score_problem_cev_v2({"problem_id": "c", "closure_modules": -0.5}, ledger_cards=[])  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            score_problem_cev_v2({"problem_id": "c", "closure_modules": 1024.9}, ledger_cards=[])  # type: ignore[arg-type]
        r_huge_cl = score_problem_cev_v2(
            {"problem_id": "part1", "closure_modules": 5000, "active_claims": 1},
            ledger_cards=[
                {
                    "problem_id": "part1",
                    "outcome": "PARTIAL_CONTOUR",
                    "obstruction_class": "MODEL_TACTIC_GAP",
                    "signature_vector": [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
                }
            ],
        )
        self.assertGreaterEqual(r_huge_cl["components"]["exact_penalty"], 0.70)
        self.assertLessEqual(r_huge_cl["components"]["oracle_bandwidth"], 0.05)
        with self.assertRaises(ValueError):
            capture_and_rank_cev_v2([{"problem_id": "a"}], top_k=-1)
        # Symmetric alias counting in _summarize_top_k
        st_a = compute_peak_field_state([])
        sum_a = _summarize_top_k(
            [{"problem_id": "PHYS-P9-01", "domain": "physics", "geometry": {"nearest_wall_dist_7d": 1.0, "nearest_proved_dist_7d": 1.0}}],
            1,
            st_a,
            [{"problem_id": "physlib-issue-1893-poisson-bracket-jacobi", "outcome": "PROVED"}],
            {},
        )
        self.assertEqual(sum_a["exact_proved_stalls"], 1)

        # 8. Wavefront oversized node, bool/float sizes, string deps, negative micro_root_bytes
        with self.assertRaises(ValueError):
            wavefront_skyline_pack({"a": [], "b": ["a"]}, {"a": 5000, "b": 100}, max_chunk_bytes=1000)
        with self.assertRaises(ValueError):
            naive_lex_topo_pack({"a": []}, {"a": 5000}, max_chunk_bytes=1000)
        with self.assertRaises(ValueError):
            wavefront_skyline_pack({"a": "bc"}, {"a": 10})  # type: ignore[dict-item]
        with self.assertRaises(ValueError):
            wavefront_skyline_pack({"a": []}, {"a": True})  # type: ignore[dict-item]
        with self.assertRaises(ValueError):
            wavefront_skyline_pack({"a": []}, {"a": 10}, micro_root_bytes=-1)

        # 9. Daemon fingerprint includes Cycle 2 shadow modules
        from orchestrator.autonomous_master_daemon import compute_daemon_code_fingerprint
        import inspect, orchestrator.autonomous_master_daemon as amd

        fp_src = inspect.getsource(compute_daemon_code_fingerprint)
        for mod_name in ("signature_alignment_v2.py", "cev_v2_skyline_engine.py", "wavefront_skyline_scheduler.py", "oma_guard_harness.py"):
            self.assertIn(mod_name, fp_src)
        self.assertNotIn("from orchestrator.signature_alignment_v2 import", inspect.getsource(amd)[:3000])


if __name__ == "__main__":
    unittest.main()
