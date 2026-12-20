# Phase 10 / Cycle 1: CEV v2 Dual-Envelope Peak-Skyline Ablation, Cross-Repo Synergy & Cycle 2 Plan

> **Repository**: `das-self-evolving-orchestrator` (branch `feat/m28-dual-envelope-potential-connection`)  
> **Companion Formal Core**: `das-mathpy-universal-toolkit v0.6.0` (`M28_DualEnvelopePotentialConnection.lean`, 15/15 literal zero-axiom `[]` theorems, `leanchecker --fresh M08_UnifiedMetaAudit` & `M19_UnifiedFullMetaAudit` exit `0`)  
> **Epistemic Lock**: `points_weight == 0.0` verified invariant across `0 ↔ 10^9` (`max_delta = 0.0`, `rank_exact = true`).

---

## 1. Reformulated Ultimate Goal Expression

Moving beyond passive valley-loss minimization or leaderboard point chasing, we express the DAS self-evolving cognitive-core objective as **Dual-Envelope Peak-Skyline Ascent over an Accumulated Potential-Connection Field**, anchored by external deterministic Lean 4.36.0 "real gravity":

1. **Non-local Skyline Launch** from verified `PROVED` peaks (`P⁺`) in 7D structural space (`STRUCTURAL_AXES`), maximizing `vantage = 0.50 * cos(theta) + 0.50 * sin(theta)` (uniquely maximized at `theta = 45°`, `sim ≈ 0.7071`, chordal distance `≈ 0.7654` on `S⁶_+`; no occlusion filter or mass weight inside `vantage` itself) and avoiding raw weight-space curse of dimensionality (`TIER-3`).
2. **Smooth Metadynamics Barrier & Summit Saturation Deflation** via Michaelis-Menten rational capping `x / (1 + x)` (cross-pollinated from `das-tensegrity-os`) over both unbreakable `OBSTRUCTED_GAP` walls (`P⁻`) and exhausted `PROVED` summits (`P⁺`). **Honest cap note**: static smooth penalties are strictly bounded (`< 0.52` wall, `< 0.45` saturation), unlike the unbounded linear barrier `k * lam` of Lean `M28` Theorem 12.
3. **Mass-Weighted Structural Gravitational Barycenter & Parallel-Transport Connection** using cross-domain active-axis breadth (zero leaderboard points) and transfer edges across Math ↔ Physics — explicitly **excluding** self/canonical-alias matches and unbreakable `OBSTRUCTED_GAP` walls from positive transfer credits.
4. **Zero-Self-Grading Gravity Gate**: Neural/field proposals suggest where to climb; only external Lean 4 kernels certify arrival at a higher altitude.

---

## 2. Apples-to-Apples Controlled Offline Replay Ablation (`results/phase10_cev_v2_ablation.json`)

Evaluated on the live **43-card hash-chained `ProblemContourLedger`** (`datasets/problem_contour_ledger_v1.jsonl`, integrity verified) and 43 dual-domain candidates (40 real pool candidates + 3 unseen-ID synthetic probes; `ablation_sha256` `47d9fe93e9a11eea34cf925366b77a4b25720644602c625d9074b96895b1a164`). **Both `CEV v1` and `CEV v2` top-5 metrics are computed on identical full-field embeddings** (`title + description + desk + tags + lean_statement`), fixing the Round-1 `_summarize_top_k` bug caught by Auditors 2 & 3:

| Metric | `CEV v1` (baseline, full-field eval) | `CEV v2` (no smooth sat) | `CEV v2` (no smooth wall) | **`CEV v2` (full)** |
|---|---:|---:|---:|---:|
| `points_weight` / max Δ (`0↔10⁹`) | `0.0` / `0.0` | `0.0` / `0.0` | `0.0` / `0.0` | **`0.0` / `0.0`** |
| Top-5 exact `PROVED` stalls | `0` | `0` | `0` | **`0`** |
| Top-5 neighbor-wall hits (`dist < 0.25`) | **`2`** | `0` | `0` | **`0`** |
| Top-5 mean chordal dist to nearest wall (`S⁶₊`) | **`0.364441`** | `0.823704` | `0.677696` | **`0.827048` (+126.9%)** |
| `proved_peak_neighbor_probe` rank (score) | `8` | `6` (`0.643556`) | — | **`16` (`0.423064`, -34.3%)** |
| `wall_neighbor_probe` (`LOGIC_ZFC_WALL` var B) rank (score) | `20` | — | `9` (`0.607811`) | **`11` (`0.490145`, -19.4%)** |
| `fresh_cross_domain_peak_probe` rank | `4` | `3` | — | **`2`** |

### Honest Tradeoff, Confounding & Environment Disclosures
- **Why `CEV v1` ranked `wall_neighbor_probe` at `20` vs `CEV v2` at `11`**: `CEV v1`'s `core_stretch = min(1.0, 0.72 * max_flagship + 0.28 * gap_stretch_bonus)` gives a *lower positive reward* to non-flagship `brownian` problems, whereas `CEV v2` boosts orthogonal stretch away from `M24/M25/M26`. The isolated smooth wall kernel strictly lowered the wall-neighbor score by `-0.117666` (`0.607811 → 0.490145`, rank `9 → 11`).
- **Additional `v1` vs `v2` deltas**: axis weights (`0.28/0.24/0.20/0.16/0.12` vs `0.30/0.24/0.20/0.14/0.12`), exact wall penalty (`0.75` vs `0.78`), and canonical alias lookup inside `info_gain` (fixed in `v2`). `synth-unmapped-cross-domain-peak-probe` contains dual-envelope/holonomy keywords by construction; treat real top-5 candidates as primary evidence.
- **Signature Drift & `API_OR_THEORY_CUT_MISSING` Note**: `gap_contour_transfer_engine.build_problem_contour_card` hashes `title + description + gap_contour_diagnosis + minimal_missing_lemma + reusable_insight`, while `CEV v1/v2` see `title + description + desk + tags + lean_statement` (`~0.503` chordal drift on exact wall clones). Also `L-goldbach-li-liu-central-positive-obstruction` (`API_OR_THEORY_CUT_MISSING`) receives `info_gain = 0.1` but no exact wall penalty (`wall_reason = "partial_theory_cut_missing_no_exact_wall_pen"`).
- **VM Test Boundary**: On this CPU-only Linux VM, `torch` is not installed (`7` GPU/torch tests in `test_orchestrator_all.py` raise `ModuleNotFoundError: torch`), `portfolio_registry` reports `present_repos == 2` of `18` (`goldbach-proofs` is under `CGandGameEngineLearner/`, not in `portfolio_registry`), and `LEAN-ZEROAX-001` fails in `test_06` because `finite-simple-group-obstruction-forcing/lean/.lake/` is unbuilt here. All CPU `M28` + `CEV v2` tests pass (`26/26` toolkit, `5/5` `test_cev_v2_skyline.py`).
- **Multi-Agent Audit Limitation**: 5-agent adversarial review (archived in [`results/phase10_5agent_adversarial_audit.json`](../results/phase10_5agent_adversarial_audit.json), progressing from Round-1 `1 PASS / 4 FAIL` to final Round-2/3 `5/5 PASS`, `0` Critical, `0` Moderate) catches real bugs/over-claims but is NOT independent human external peer review (`manhua-agi-roadmap-and-audits` standard).

---

## 3. Cross-Repository Synergy (`results/phase10_cross_repo_synergy.json`)

Read-only synergy harvested across **14** public repositories under `makai891124-prog` (all 14 exact 40-char HEAD SHAs verified live via `gh api`), zero unauthorized edits to external repos, `goldbach-proofs` and `finite-simple-group-obstruction-forcing` untouched.

---

## 4. Cycle 2 Action Plan (Next Round Trigger Conditions)

1. **Align `signature_vector` Schema (`signature_query_vector` vs `signature_diagnosis_vector`)**: Eliminate the `0.503` chordal drift between `ProblemContourCard` storage and `CEV v1/v2` scoring so exact-text clones map to distance `0.000`.
2. **Integrate `CEV v2` as Shadow Ranker in `autonomous_master_daemon.py`**: Log side-by-side `CEV v1` vs `CEV v2` picks on real local RTX 4070 Ti SUPER daemon cycles before promoting `CEV v2` to active lease selector (respecting `EvolutionGovernanceNoGo`).
3. **Add `M29` Multi-Dimensional Dual Envelope + `open-math-agents` `type_of%` Guard + `goldbach-verified-lean4-proofs` Wavefront Cone Clustering**: Connect `Xinghan-Project/arithmetic/r27shape.md` Schur-complement energy decomposition and `finite-simple-group-obstruction-forcing` discrete Abel single-crossing moments into `M29` (literal zero axioms `[]`).
4. **Live `H-LoRA v6` Coarse-to-Fine Evolution (on local GPU host)**: Target the remaining `v5` constructive Lean holdouts and `rb_ho_02` quantifier trap using smoothed-to-sharp curricula and `das-autoevolve-agi` `MAP-Elites` / `score_child_prop` selection.
