# Phase 19 / Cycle 10 Report — Held-Out Adaptive Scale Selector, `mathpy` Queue `#41–#50` & 29-Repo Drift

- **Scheduler**: [`orchestrator/adaptive_scale_cone_scheduler.py`](../orchestrator/adaptive_scale_cone_scheduler.py) (`extract_dag_scale_features`, `select_scale_params`, `adaptive_scale_cone_skyline_pack`, `run_phase19_adaptive_scale_heldout_sweep`)
- **Train/held-out sweep receipt** (`sort_keys=True`, excl. `receipt_sha256`): [`results/phase19_adaptive_scale_heldout_sweep.json`](../results/phase19_adaptive_scale_heldout_sweep.json) (`receipt_sha256`: `e3aee30b390ef2eeab72f582c25d9047b594d07bba3ca5e18ca528d5d461017a`, `train_seeds_disjoint_from_heldout: true`, `points_weight == 0.0`)
- **`mathpy@eeea77e0` queue `#41–#50` audit** (`sort_keys=True`, excl. `receipt_sha256`): [`results/phase19_mathpy_q41to50_scope_audit.json`](../results/phase19_mathpy_q41to50_scope_audit.json) (`yaml=199`, `preprints=748`, `all_md=749` (incl. `overview.pdf`), `12` PDFs: `5 YC / 7 -C`, `formalized_in: []`, `points_weight == 0.0`, `receipt_sha256`: `1c935264cfa9dbf8f3f63056b6cd0650673abad968e7a9cc88b5a5c63bfb52ac`)
- **29/29 GitHub repo drift check** (`sort_keys=True`, excl. `receipt_sha256`): [`results/phase19_29repo_drift_check.json`](../results/phase19_29repo_drift_check.json) (`29/29` checked, `drifted: ['das-mathpy-universal-toolkit', 'das-self-evolving-orchestrator']`, `snapshot_utc`: `2026-12-24T06:05:10Z`, `points_weight == 0.0`, `receipt_sha256`: `d0633cb8cb48a7a36047d26c60beb3f69b13439f2c2897a0b8cee705d694a5f4`)
- **Companion `M37 v0.15.0` toolkit receipts**: `das-mathpy-universal-toolkit/lean/M37_AdaptiveScaleMathpyQ31To40Core.lean` (`2,207` lines, `211/211` user-written declarations literal `[]`, `516/520` `.olean` consts `#[]`, only 4 unused auto-generated `*.injEq` carry `[propext]`; total `33` Lean files, `250` headline theorems, `172` literal `[]` in `M24–M37`, `183` overall), `das-mathpy-universal-toolkit/results/m37_benchmarks.json` (`a78f0c413fe98033c56cdacfdac82f28d1c82b507b58200cd4434b971c5c54f5`), `das-mathpy-universal-toolkit/results/universal_toolkit_v0150_benchmarks.json` (`a5581a12d57d44f1f2f2a23b9faf990ef5ffa65469faab1ec965a0f4fb2b755d`, `36/36` engines), and High-School Study Guide `das-mathpy-universal-toolkit/docs/HIGH_SCHOOL_STUDY_GUIDE_AND_HANDBOOK.md`.
- **5-agent adversarial review**: **`5/5 PASS`** (`0 Critical, 0 Moderate`; R1 `4/5 PASS, 1/5 FAIL` → fixes applied → targeted R2 `4/4 PASS` + Lean Kernel carried from R1 + Wave 9 PR review fixes, `56/56 OK` excl. `phase11` / `63/63 OK` incl. `phase11` normal & `-O`; [`results/phase19_5agent_adversarial_audit.json`](../results/phase19_5agent_adversarial_audit.json) `401e46bc5d4b17da14632c6107993703e6d77a6653b213fa3529b8bbbf994f4f`; automated same-model AI review, not external human peer review).

## 1. Pre-Registered Rule Tables (Fitted ONLY on `phase18_s01..s10`)

- `sel_mono_theta`: `N ≤ 150 → (1, 1, None)`, `N > 150 → (1, 10, None)` (weakly decreasing `θ`, no pinning).
- `sel_mono_joint`: `N ≤ 150 → (1, 1, None)`, `150 < N ≤ 350 → (1, 1, 2)`, `N > 350 → (1, 4, 0)` (weakly decreasing `θ` AND `Δ`, `None = +∞`).
- `sel_fitted_4tier`: `N ≤ 150 → (1, 1, None)`, `150 < N ≤ 350 → (1, 1, 2)`, `350 < N ≤ 750 → (1, 4, 0)`, `N > 750 → (3, 20, None)`.

Joint success criterion (locked in Cycle 10 prior to evaluating held-out seeds `phase19_s11..s20`; not listed verbatim in the Phase 18 Cycle 10 preview): on held-out seeds `phase19_s11..s20`, mean peak `≤ lazy` at **all 4 scales** AND `chunks ≤ lazy` in **40/40**.

### 1.1 Train Split (`phase18_s01..s10`, 40 shuffled configs, `cap = 12000`)

| Method | `100n` Peak (Δ) / Chunks | `200n` Peak (Δ) / Chunks | `500n` Peak (Δ) / Chunks | `1000n` Peak (Δ) / Chunks | W/T/L (`chunks ≤ lazy`) |
|---|---|---|---|---|---|
| `lazy` | 84,075.6 (+0.0) / 15.30 | 120,151.9 (+0.0) / 35.20 | 233,422.5 (+0.0) / 81.00 | 300,024.8 (+0.0) / 154.00 | baseline |
| `sel_mono_theta` | 83,787.0 (-288.6) / 15.00 | 120,151.9 (+0.0) / 35.20 | 233,333.2 (-89.3) / 78.20 | 295,845.9 (-4,178.9) / 149.80 | `10/20/10` (`40/40`) |
| `sel_mono_joint` | 83,787.0 (-288.6) / 15.00 | 119,591.6 (-560.3) / 33.70 | 232,883.4 (-539.1) / 79.80 | 297,648.4 (-2,376.4) / 152.60 | `10/23/7` (`40/40`) |
| `sel_fitted_4tier` | 83,787.0 (-288.6) / 15.00 | 119,591.6 (-560.3) / 33.70 | 232,883.4 (-539.1) / 79.80 | 294,927.0 (-5,097.8) / 146.00 | `12/19/9` (`40/40`) |
| `theta_1_10` | 84,075.6 (+0.0) / 15.30 | 120,151.9 (+0.0) / 35.20 | 233,333.2 (-89.3) / 78.20 | 295,845.9 (-4,178.9) / 149.80 | `8/24/8` (`40/40`) |
| `theta_3_20` | 84,075.6 (+0.0) / 15.30 | 121,644.5 (+1,492.6) / 33.50 | 235,512.4 (+2,089.9) / 74.50 | 294,927.0 (-5,097.8) / 146.00 | `12/12/16` (`40/40`) |
| `pin_1_4_gap0` | 84,075.6 (+0.0) / 15.30 | 120,417.4 (+265.5) / 35.10 | 232,883.4 (-539.1) / 79.80 | 297,648.4 (-2,376.4) / 152.60 | `6/28/6` (`40/40`) |
| `pin_1_4_gap5` | 84,075.6 (+0.0) / 15.30 | 120,479.2 (+327.3) / 34.40 | 235,452.1 (+2,029.6) / 76.50 | 296,435.1 (-3,589.7) / 151.10 | `12/16/12` (`40/40`) |
| `pin_1_1_gap2` | 84,075.6 (+0.0) / 15.30 | 119,591.6 (-560.3) / 33.70 | 235,711.1 (+2,288.6) / 77.70 | 304,320.4 (+4,295.6) / 151.60 | `10/19/11` (`40/40`) |
| `packed` | 82,413.5 (-1,662.1) / 15.00 | 132,484.9 (+12,333.0) / 30.70 | 242,378.5 (+8,956.0) / 67.90 | 316,971.2 (+16,946.4) / 137.00 | `15/0/25` (`40/40`) |
| `lazy_noflush` | 82,681.6 (-1,394.0) / 15.00 | 138,670.1 (+18,518.2) / 30.70 | 252,585.3 (+19,162.8) / 68.10 | 329,804.4 (+29,779.6) / 136.70 | `12/0/28` (`40/40`) |

All three selectors **PASS** on train (`all_4_scales_mean_peak_le_lazy: true`, `40/40` `chunks ≤ lazy`).

### 1.2 Strictly Held-Out Split (`phase19_s11..s20`, 40 shuffled configs, `cap = 12000`)

| Method | `100n` Peak (Δ) / Chunks | `200n` Peak (Δ) / Chunks | `500n` Peak (Δ) / Chunks | `1000n` Peak (Δ) / Chunks | W/T/L (`chunks ≤ lazy`) |
|---|---|---|---|---|---|
| `lazy` | 83,549.6 (+0.0) / 15.50 | 118,094.0 (+0.0) / 35.80 | 220,046.4 (+0.0) / 80.30 | 290,518.3 (+0.0) / 155.20 | baseline |
| `sel_mono_theta` | 86,754.1 (+3,204.5) / 15.00 | 118,305.5 (+211.5) / 35.70 | 218,186.9 (-1,859.5) / 78.10 | 293,344.7 (+2,826.4) / 150.70 | `8/15/17` (`40/40`) |
| `sel_mono_joint` | 86,754.1 (+3,204.5) / 15.00 | 119,397.3 (+1,303.3) / 34.40 | 220,409.2 (+362.8) / 79.70 | 291,492.5 (+974.2) / 153.60 | `2/20/18` (`39/40`) |
| `sel_fitted_4tier` | 86,754.1 (+3,204.5) / 15.00 | 119,397.3 (+1,303.3) / 34.40 | 220,409.2 (+362.8) / 79.70 | 298,871.2 (+8,352.9) / 147.50 | `2/18/20` (`40/40`) |
| `theta_1_10` | 83,549.6 (+0.0) / 15.50 | 118,305.5 (+211.5) / 35.70 | 218,186.9 (-1,859.5) / 78.10 | 293,344.7 (+2,826.4) / 150.70 | `8/21/11` (`40/40`) |
| `theta_3_20` | 83,648.2 (+98.6) / 15.20 | 118,277.8 (+183.8) / 34.00 | 221,316.2 (+1,269.8) / 75.20 | 298,871.2 (+8,352.9) / 147.50 | `11/9/20` (`40/40`) |
| `pin_1_4_gap0` | 83,549.6 (+0.0) / 15.50 | 118,937.8 (+843.8) / 35.40 | 220,409.2 (+362.8) / 79.70 | 291,492.5 (+974.2) / 153.60 | `2/28/10` (`39/40`) |
| `pin_1_4_gap5` | 83,549.6 (+0.0) / 15.50 | 118,172.5 (+78.5) / 34.60 | 219,914.2 (-132.2) / 76.70 | 297,249.0 (+6,730.7) / 151.30 | `7/16/17` (`39/40`) |
| `pin_1_1_gap2` | 83,549.6 (+0.0) / 15.50 | 119,397.3 (+1,303.3) / 34.40 | 218,589.6 (-1,456.8) / 78.10 | 296,389.1 (+5,870.8) / 152.40 | `6/17/17` (`39/40`) |
| `packed` | 89,561.5 (+6,011.9) / 15.00 | 134,919.5 (+16,825.5) / 30.80 | 234,483.6 (+14,437.2) / 68.30 | 299,865.7 (+9,347.4) / 137.40 | `10/0/30` (`40/40`) |
| `lazy_noflush` | 83,141.2 (-408.4) / 15.00 | 131,977.1 (+13,883.1) / 30.60 | 244,414.8 (+24,368.4) / 68.20 | 322,536.5 (+32,018.2) / 136.90 | `8/1/31` (`40/40`) |

### 1.3 Honest Negative Finding — Complete Train → Held-Out Overfitting Collapse

**All 3 pre-registered selectors FAIL the joint held-out criterion (`passes_joint_success_criterion: false`)**:
1. **`sel_mono_theta`**: `pass_all4 = false`, `chunks ≤ lazy = 40/40`, W/T/L `8/15/17`. Beats `lazy` only on `500n` (`-1,859.5` B, `-2.20` chunks); loses `+3,204.5` B (`100n`), `+211.5` B (`200n`), and `+2,826.4` B (`1000n`).
2. **`sel_mono_joint`**: `pass_all4 = false`, `chunks ≤ lazy = 39/40` (exception: 1000node_16cone `phase19_s15` (`158` vs `155` chunks)), W/T/L `2/20/18`. Loses mean peak to `lazy` on **all 4 scales**.
3. **`sel_fitted_4tier`**: `pass_all4 = false`, `chunks ≤ lazy = 40/40`, W/T/L `2/18/20`. On `1000n`, `theta_3_20` flipped from **`-5,097.8` B** on train to **`+8,352.9` B** on held-out!
4. On held-out `1000n` (`lazy = 290,518.3` B) and `200n` (`lazy = 118,094.0` B), **zero** of the 5 evaluated static `θ` or `pin` baselines beat `lazy`'s mean peak (`lazy` itself sits on the Pareto frontier for both scales). Meanwhile on held-out `500n`, `theta_1_10` (`-1,859.5` B), `pin_1_1_gap2` (`-1,456.8` B), and `pin_1_4_gap5` (`-132.2` B) did beat `lazy` (note: omitted `pin_1_4_gap2` from the Phase 18 config set beats `lazy` on held-out `500n` by `-3,663.5` B), and on held-out `100n`, `lazy_noflush` (`-408.4` B, `15.00` chunks) uniquely formed the Pareto frontier.

**Scientific takeaway**: 10-seed name-permutation sweeps have too much variance to tune static `(θ, Δ)` thresholds by node count `N` alone; apparent Phase 18 wins at `1000n` (`theta_3_20`: `-5,097.8` B) and `200n` (`pin_1_1_gap2`: `-560.3` B) were seed-sample noise / overfitting.

## 2. `mathpy@eeea77e0` Queue `#41–#50` Scope Audit (`points_weight == 0.0`)

All third-party manuscripts are treated strictly as research provenance data, never as Lean axioms; all 10 families remain `formalized_in: []` (queued conservatively for Cycle 11 `M38` review).

| Rank | Family | Title | PDFs | Matrix |
|---:|---|---|---:|---|
| `#41` | `383` | Diophantine problems | `3` | `YC` |
| `#42` | `005` | Irrationality of Catalan’s constant | `1` | `-C` |
| `#43` | `007` | Ordinary two-point correlations and the corrected Elliott conjecture | `1` | `-C` |
| `#44` | `008` | The Deligne–Drinfeld conjecture | `1` | `YC` |
| `#45` | `012` | Independent largest prime factors of consecutive integers | `1` | `-C` |
| `#46` | `013` | Ostmann’s inverse Goldbach conjecture | `1` | `-C` |
| `#47` | `015` | Torus-packet equidistribution in prime, quartic, and sextic degrees | `1` | `-C` |
| `#48` | `021` | A quadratic bound for Jacobsthal’s function | `1` | `YC` |
| `#49` | `023` | Patterson's first moment for cubic Gauss sums | `1` | `-C` |
| `#50` | `024` | An asymptotic formula for the number of totients | `1` | `-C` |

## 3. Cycle 11 Plan (`M38 v0.16.0` + `Phase 20`)

1. **`Phase 20`**: Replace static 10-seed `(θ, Δ)` fitting with (a) **50-seed statistical power sweep** (computing exact integer-sum mean + min/median/IQR/p90 across `phase20_s01..s50`) to measure the true variance of `theta_*` and `lazy` before any further tuning; and (b) test a **structure-driven dynamic consumer-death proxy** (tracking live consumer count / remaining fanout instead of static `height_memo` or `N`).
2. **`M38 v0.16.0`**: Audit/formalize finite cores from `mathpy` `#41–#50` (`383` Diophantine local obstructions, `005` Catalan rational partial sums, `012`/`013`/`021`/`024` arithmetic finite witnesses); advance `FSG` Abel general `n`-th root lemma schema or `64`-th-root check; extend `Welch` ETF bounds; continue strict `literal []` Lean 4.36.0 discipline.
3. **5-agent independent adversarial review** (automated same-model AI review, not external human peer review) → stacked PRs.
