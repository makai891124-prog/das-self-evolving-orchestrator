# Phase 11 (Cycle 2): Signature Alignment, `oma_guard` Anti-Bypass Harness, Wavefront DAG Scheduler, Daemon Shadow Hook & Cycle 3 Plan

## 1. Scope & Safety Governance
- **Repository**: `makai891124-prog/das-self-evolving-orchestrator`
- **Branch**: `feat/phase11-signature-align-oma-guard-shadow` (pending stacked PR on PR `#1` `feat/m28-dual-envelope-potential-connection`)
- **Unmodified protected surfaces**: `datasets/problem_contour_ledger_v1.jsonl` (43 entries, SHA-256 chain valid, head `99463478ed1ed588fc29c46d961ef21ee46cf665aa62c414d173d51222f1b1f6`), `orchestrator/capability_problem_capturer.py` (CEV v1 remains active selector), `finite-simple-group-obstruction-forcing`, and `CGandGameEngineLearner/goldbach-proofs`.
- **Zero-points-weight rule**: `points_weight == 0.0` strictly enforced (`bool` rejected; `points_perturbation_max_delta == 0.0`, `points_perturbation_rank_exact == true`).
- **Shadow-mode governance (`das-unified-ql-agi` `EvolutionGovernanceNoGo` + `b3_thm08_closed_agi_universal_self_grading_no_go`)**: `autonomous_master_daemon.py` writes `results/phase11_cev_v2_shadow_queue.json` strictly alongside `results/phase9_cev_priority_queue.json` (wrapped in `try/except` so shadow errors can never abort CEV v1 dispatch) without replacing CEV v1 active lease selection until live RTX 4070 Ti SUPER shadow telemetry completes.

## 2. Signature Alignment & Bidirectional Alias Isolation (`orchestrator/signature_alignment_v2.py` + `cev_v2_skyline_engine.py`)
In Cycle 1, `CEV v2` compared candidate `title + description` vectors against historical ledger cards stored with `gap_contour_diagnosis + minimal_missing_lemma` vectors, causing up to `0.503039` chordal drift on exact wall clones.

Cycle 2 derives a non-destructive aligned view (`results/phase11_aligned_contour_view.json`) pairing `signature_query_vector` and `signature_diagnosis_vector`, enforces strict `int` validation on `closure_modules` (defaulting to `None` for apples-to-apples ablation parity), fixes **bidirectional (forward & reverse) canonical alias isolation** directly inside `score_problem_cev_v2` (preventing reverse-alias transfer leakage AND preserving alias `OBSTRUCTED_GAP` walls), and filters reported `cross_domain_transfers` by `target_problem_id` (**`40/40`** live pool candidates retain valid non-empty transfers!).

Live controlled ablation (`results/phase11_signature_align_ablation.json`, `ablation_sha256`: `bcd848e9445857c59b3df7da98b033e4c7faf614869425fdab0ead277ca9c6a8`, `shadow_receipt_sha256`: `f018da38e8802606c3fffa44797dffbe30328250024d37d28c2064c9d1113e75`):

| Metric | Reference Set | Unaligned `CEV v2` | Aligned `CEV v2` | Honest Interpretation |
|---|---|---:|---:|---|
| Stored vs query drift (`>1e-6`) | 43 ledger cards | 32 / 43 | — | Phase 10 mismatch confirmed |
| Diagnosis vs query drift (`>1e-6`) | 43 ledger cards | 32 / 43 (`mean=0.242932, max=0.884031`) | 32 / 43 (unchanged property of distinct text fields) | Separate fields remain distinct |
| Query-vs-query lookup drift | Aligned ledger | — | **`0.0` / `0.0`** | Exact parity when cloning query text |
| Exact wall clone (`L-brownian-buried-points-marked-closure`) drift | Source wall card | `0.503039` (`cos=0.873476`) | **`0.0` (`cos=1.0`)** | Drift completely eliminated |
| Exact wall clone score / rank | 41-item eval pool | `0.507613` (`#9`) | **`0.386748` (`#14`)** | Stronger smooth penalty (`closure_modules=None` parity) |
| Top-5 mean wall distance | `unaligned_walls` | `0.807729` | **`0.788866`** (`-0.018863`) | Same-ref controlled comparison slightly closer to old walls |
| Top-5 mean proved distance | `unaligned_proved` | `0.626512` | **`0.634549`** (`+0.008037`) | Same-ref delta reverses vs cross-ref |
| Top-5 mean wall distance | `aligned_walls` | — | `0.862213` | Measured against aligned wall query vectors |
| Top-5 mean proved distance | `aligned_proved` | — | `0.587539` | Measured against aligned proved query vectors |
| Top-5 `wall_hits_lt_025` | Both sets | `0` | `0` | Zero close wall collisions |
| `points_weight` / max perturbation delta | All 41 items | `0.0` / `0.0` | `0.0` / `0.0` | Strict zero-points invariance |

*Honesty note*: Evaluating `aligned_v2_top5` on `unaligned_walls`/`unaligned_proved` reverses both Top-5 mean-distance deltas compared to cross-reference numbers (`0.862213` / `0.587539`). Therefore, active promotion remains blocked in shadow mode pending live multi-cycle telemetry.

## 3. Hardened Anti-Shadowing & Separate-Module Nonce Verifier (`orchestrator/oma_guard_harness.py`)
Informed by `makai891124-prog/open-math-agents` (`adcdc1aaf73eb1ee8df46b55226e5ca613d87f31`, pushed `2026-12-20T23:03:44Z`, `tools/oma_guard.lean`) and architecturally hardened after Round 1 & Round 2 adversarial audits:
- **Strict `import` allowlist** (default: ZERO imports permitted — blocks `import «Lean»`, `import Lake`, `import Init.Meta`, etc. by design instead of brittle denylisting).
- **Stack-based Lean 4 lexer** strips `--` comments, nested `/- ... -/` comments, char literals (`'"'`, `'\''`), ordinary strings, raw strings (`r#*...#"..."#...#`), and interpolated strings (`s!"..."`/`f!"..."`/`m!"..."` keeping `{ ... }` code visible so `s!"{sorry}"` and `s!"a {'"'} b"` cannot bypass or desynchronize!), failing closed on unterminated constructs.
- Blocks `elab`/`elab_rules`/`macro`/`macro_rules`/`syntax`/`run_cmd`/`run_elab`/`command_elab`/`term_elab`/`addDeclCore`/`addConstAsync`/`modifyEnv`/`elabCommand`/`initialize`/`set_option`/`attribute`/`logInfo`/`logAt`/`MessageLog.add`/`messages.add`/`IO.print*`/`IO.FS`/`putStrLn`/`IO.getStdout`/`dbg_trace`/`#eval`/`#print axioms`/`System.*`, dangerous `@[...]` attributes, unicode/guillemet `axiom`, `sorryAx`, `ofReduceBool`, `trustCompiler`, and `@[csimp]`.
- Tracks `namespace`, horizontal-only `section [ident]`, unnamed `mutual`, strict `end` matching (mismatched `end WRONG` never pops enclosing namespaces), dotted guillemet paths (`«_root_».DAS.target`), multiline declarations, and non-colliding `target_short` reporting.
- **Separate-module live Lean 4 audit**: compiles candidate source to `Cand.olean` inside an isolated temp directory (rejecting `sorry` warnings) and executes `#eval IO.println "<NONCE>"` + `#print axioms _root_.<target>` from a **separate** trusted `AuditDriver.lean`, rejecting duplicate target reports, `sorry` warnings, and unexpected post-nonce lines.
- **Boundary**: Defense-in-depth only, NOT an OS sandbox; untrusted code in CI still requires container isolation and `leanchecker --fresh`.

## 4. Wavefront DAG Cone Scheduler (`orchestrator/wavefront_skyline_scheduler.py`)
Ported from `makai891124-prog/goldbach-verified-lean4-proofs` (`75a8b432724fafee46a91f142093435908af45df`, `tools/goldbach_ci_optimizer.py` `wavefront_pack_dag`) with iterative bottom-levels (safe on deep 1500+ node chains), full-node negative-size validation, and Hasse acyclicity enforcement.

Benchmark (`results/phase11_wavefront_benchmark.json`):

| Metric | `wavefront_skyline_pack` | `naive_lex_topo_pack` | Comparison |
|---|---:|---:|---|
| Chunk count | 4 | 4 | Equal |
| Intra-chunk edges | **10** | 8 | `+2` better locality |
| Cross-chunk node edges | **9** | 11 | **`-2` fewer cross-chunk deps** |
| Raw chunk import edges | **5** | 6 | `-1` |
| Hasse redundant edges pruned | 1 | 3 | — |
| Minimal Hasse chunk edges | 4 | **3** | **`+1` (`minimal_hasse_edge_reduction = -1`)** |

*Honest trade-off*: Depth-layer wavefront packing reduces cross-chunk node edges (`11 → 9`) and improves intra-chunk locality (`8 → 10`), while the naive lexicographical chain happens to yield 3 minimal Hasse chunk edges vs 4 (`-1`). No universal Hasse superiority is claimed.

## 5. Full 29-Repo Portfolio Catalog/Inventory (`results/phase11_full_29repo_synergy.json`)
All **29/29** public `makai891124-prog` repositories (**23 original, 6 forks**: `HyperSSM`, `gr-qc`, `math-preprints`, `mathpy`, `open-math-agents`, `rlm`) are catalogued with live 40-character HEAD SHAs verified via `gh api` (receipt SHA-256 `53419db97858d7686ec55d4961f84797097cc010a6fc22dc66a4575589d1bcf9`), distinguishing active theorem/code contributors from reference/deferred repos.

## 6. Honest Environment Limitations & Test Summary
- `das-self-evolving-orchestrator` (`tests/test_cev_v2_skyline.py` + `tests/test_phase11_cycle2.py`): **12/12 OK** (incl. live Lean 4.36.0 `Cand.olean` + `AuditDriver.lean` nonce audit and Round-4 5-agent cross-review regressions).
- `das-mathpy-universal-toolkit` (`unittest discover -s tests`): **37/37 OK**.
- `das-self-evolving-orchestrator` (`unittest discover -s tests`): 30 tests total (18 in `test_orchestrator_all.py`, 5 in `test_cev_v2_skyline.py`, 7 in `test_phase11_cycle2.py`); when run in a CPU-only VM without `torch` / sibling repos, `test_orchestrator_all.py` hits missing-`torch` / sibling-presence environment failures.
- **Round-4 5-agent cross-review fixes applied**: hardened `oma_guard_harness.py` (guillemet lexer mode, block-comment whitespace separation, strict `import` statement check, `«end»`/dotted-namespace scope handling, minimal sanitized subprocess env, stdout+stderr `sorry` checks, process-group timeout kill, strict nonce line splitting), guarded lazy shadow import and expanded daemon fingerprint in `autonomous_master_daemon.py`, tightened `cev_v2_skyline_engine.py` (`bool` config, `active_axes`, strict `int` `closure_modules`, independent `>1024` penalty, `oracle_bw` contention monotonicity, `math.hypot`, `model_gap_leverage` clamp, `nearest_peak_id`, `top_k >= 0`, symmetric `_summarize_top_k` aliases), passed precomputed `field_state` and real `points`/`score_hint` perturbation in `signature_alignment_v2.py`, and enforced strict sizing + $O(N^2)$ incremental readiness in `wavefront_skyline_scheduler.py`.
- **Same-model review disclaimer**: The 5-agent adversarial audit is performed by 5 independent read-only subagent contexts running the same model family — useful for catching real bugs (as demonstrated in Rounds 1–2!), but **not** equivalent to external human peer review.

## 7. Cycle 3 Next-Round Plan
1. **`M30` General Odd-Cycle Strong Duality, Full Discrete Abel Bridge & `L₈` (Lean 4.36.0 `[]`)**: generalize `M29` Theorem 9 to arbitrary `n`-vertex odd-signed cycles (`List`-indexed induction) and `d`-simplex barycentric hull exclusion; port full `WPow k 0 = 2` + `list_abel_identity` from `SpectralSieveAndSingleCrossing.lean` and prove `WPow k` monotonicity for all `k ≥ 3`; formalize `n`-cell weighted Cauchy–Schwarz and octonion `L₈(a)ᵀL₈(a) = N(a)I₈` in literal `[]` Lean.
2. **Live RTX 4070 Ti SUPER Shadow Telemetry & `H-LoRA v6`**: run `autonomous_master_daemon.py` on the GPU host to collect live `phase11_cev_v2_shadow_queue.json` vs `CEV v1` regret, re-run `test_orchestrator_all.py` with `torch` and all 18 sibling repos mounted, benchmark `QRLM-CUDA`/`hyperssm-massive-qsim` quaternion kernels, and execute coarse-to-fine `H-LoRA v6` evolution strictly under `lean.exe 4.36.0` blind holdout gates.
3. **`mathpy` 379-Family Scope Reconciliation & `rlm`/`H2Q-MicroStream`**: systematically map `mathpy/lean/docs/*.md` scope exclusions against `M01`–`M30` and evaluate bounded-RAM streaming layouts for larger DAG wavefront schedules.
4. **External Promotion Gate**: only promote `CEV v2` from shadow mode to active dispatch after multi-cycle live regret demonstrates `0.0%` regression on `FROZEN_ANCHORS_20` and strictly fewer wall collisions than `CEV v1`.
