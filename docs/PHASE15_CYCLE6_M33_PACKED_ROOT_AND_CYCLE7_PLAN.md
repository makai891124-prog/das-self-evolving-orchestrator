# Phase 15 / Cycle 6 Report — Packed-Root Cone Streaming, End-to-End Name-Sensitivity Sweep, `mathpy` Queue `#6–#15` & 29-Repo Drift Check

- **Scheduler**: [`orchestrator/packed_root_cone_scheduler.py`](../orchestrator/packed_root_cone_scheduler.py) (`packed_root_cone_skyline_pack`, `build_1000node_16cone_dag()`, `relabel_dag_shuffled_names()`)
- **Benchmark receipt** (`sort_keys=True`, excl. `receipt_sha256`): [`results/phase15_packed_root_cone_benchmark.json`](../results/phase15_packed_root_cone_benchmark.json) (`receipt_sha256`: `aa089d0ab40ec5d7f3f83ab75a33ccbeb5ce592535eaa84cacd76071dd2f39f0`)
- **`mathpy@eeea77e0` queue `#6–#15` scope audit** (`sort_keys=True`, excl. `receipt_sha256`): [`results/phase15_mathpy_next10_scope_audit.json`](../results/phase15_mathpy_next10_scope_audit.json) (`yaml_pdf_count: 199`, `contents_pdf_count: 748` via balanced-paren `CAT(0)` regex, `28` PDFs: `13 YC / 15 -C / 0 Y- / 0 --`, `points_weight == 0.0`, `receipt_sha256`: `75a29b4cc12d04586ba422d681b68d6270d0dc60592fdd7ef71f8b2d3bcdb86a`)
- **29/29 GitHub repo live drift check** (`sort_keys=True`, excl. `receipt_sha256`): [`results/phase15_29repo_drift_check.json`](../results/phase15_29repo_drift_check.json) (`29/29` checked, `drifted: ['das-mathpy-universal-toolkit', 'das-self-evolving-orchestrator']`, `points_weight == 0.0`, `receipt_sha256`: `03b21371089cfd910b3a548736a5ef878baf2017051a5af9776cd50c78db01cf`)

## 1. Controlled 5-Way × 16-Config Streaming Benchmark (ALL Wins & Losses)

| Config | `packed` peak (B) | `lazy` peak (B) | `ca` peak (B) | `naive` peak (B) | `wf` peak (B) | `pk − nv` (B) | `pk − lz` (B) | `pk − nv` cross | Chunks `pk/lz/nv` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `100node_5cone_cap8000` | `70,798` | `57,436` | `62,747` | **`44,476`** | `78,495` | `+26,322` | `+13,362` | **`-10`** | `22/27/23` |
| `100node_5cone_cap12000` | `79,694` | **`65,827`** | `68,280` | `68,918` | `100,918` | `+10,776` | `+13,867` | `+10` | `15/21/15` |
| `100node_5cone_cap24000` | **`93,639`** | `125,629` | `109,364` | `115,315` | `139,512` | **`-21,676`** | **`-31,990`** | `+16` | `7/11/7` |
| `200node_8cone_cap8000` | `117,223` | `110,935` | `107,469` | **`80,346`** | `126,286` | `+36,877` | `+6,288` | **`-34`** | `46/54/48` |
| `200node_8cone_cap12000` | `138,673` | `141,364` | `136,755` | **`112,624`** | `154,420` | `+26,049` | **`-2,691`** | `+6` | `30/41/31` |
| `200node_8cone_cap24000` | `207,539` | **`183,771`** | `191,097` | `206,994` | `233,008` | `+545` | `+23,768` | `+15` | `15/27/15` |
| `500node_12cone_cap8000` | `214,404` | `198,944` | `170,209` | **`151,693`** | `217,898` | `+62,711` | `+15,460` | **`-67`** | `104/124/108` |
| `500node_12cone_cap12000` | `264,464` | `266,436` | `259,617` | **`222,550`** | `264,889` | `+41,914` | **`-1,972`** | `+39` | `68/94/69` |
| `500node_12cone_cap24000` | `399,978` | `424,846` | `350,219` | **`349,701`** | `423,227` | `+50,277` | **`-24,868`** | `+74` | `33/55/33` |
| `1000node_16cone_cap8000` | `294,040` | `294,432` | **`174,563`** | `190,353` | `336,224` | `+103,687` | **`-392`** | **`-138`** | `209/238/218` |
| `1000node_16cone_cap12000` | `323,472` | `334,619` | `359,451` | **`270,280`** | `426,685` | `+53,192` | **`-11,147`** | `+37` | `135/165/140` |
| `1000node_16cone_cap24000` | `540,382` | **`456,630`** | `478,314` | `468,051` | `564,572` | `+72,331` | `+83,752` | `+108` | `66/90/67` |
| `100node_5cone_shuffled_cap12000` | `79,510` | **`79,397`** | `94,124` | `87,169` | `100,918` | **`-7,659`** | `+113` | **`-16`** | `15/15/15` |
| `200node_8cone_shuffled_cap12000` | `136,017` | **`131,531`** | `139,829` | `136,576` | `154,420` | **`-559`** | `+4,486` | **`-25`** | `31/41/31` |
| `500node_12cone_shuffled_cap12000` | `262,110` | **`218,166`** | `236,406` | `260,612` | `264,889` | `+1,498` | `+43,944` | **`-48`** | `68/79/69` |
| `1000node_16cone_shuffled_cap12000` | `352,338` | **`265,644`** | `278,573` | `383,997` | `414,371` | **`-31,659`** | `+86,694` | **`-89`** | `136/152/139` |

### Key Scientific Discovery & Methodological Caveat (End-to-End Name Sensitivity)
1. **`naive_lex_topo`'s Cycle 4–5 advantage was a lexicographic naming artifact**: under hash-scrambled `n_<10hex>` node names (`cap12000`), `naive` (which ignores `_compute_cone_ids`) explodes from `68,918 → 87,169` (`100n`), `112,624 → 136,576` (`200n`), `222,550 → 260,612` (`500n`), and **`270,280 → 383,997` (`+113,717` B on `1000n`!)**.
2. **Important caveat on cone-based schedulers (`cone_aware`, `lazy_root_cone`, `packed_root_cone`)**: `relabel_dag_shuffled_names()` maps nodes to `n_<10hex>`, stripping the `cNN_*` prefixes parsed by `_compute_cone_ids`. Thus all 3 cone-based schedulers switch cone partitions (`13→8` on `100n`, `20→12` on `200n`, `32→20` on `500n`, `48→32` on `1000n`), and single-seed tie-breaking induces high variance (e.g., `281k–366k` B across 5 seeds on `1000n cap12000`). The 5-way shuffled benchmark therefore measures **end-to-end name sensitivity**, **not** an isolated ordering ablation (true ordering isolation requires a name-independent `cone_of` override in Cycle 7).
3. **`packed_root_cone` wins `16/16` vs `wavefront_skyline`, `16/16` fewer-or-equal chunks vs `lazy_root_cone` (`15/16` strictly fewer), `4/16` lower peak vs `naive`, `4/16` lower peak vs `cone_aware`, `6/16` lower peak vs `lazy`, `8/16` fewer cross-edges vs `naive`, `4/4` fewer cross-edges vs `naive` on shuffled names, and `3/4` lower peak vs `naive` on shuffled names** (up to `-31,659` B), with lowest peak overall on `100node_5cone_cap24000` (`93,639` B).
4. **Honest negative finding**: upfront compaction of micro-roots into shared prefix chunks **pins those chunks resident across all cones**, causing `packed` to lose peak RAM to `lazy_root_cone` on `10/16` configs (up to **`+86,694` B** on `1000node_shuffled_cap12000`: `352,338` vs `265,644`!) and to `naive` on `12/16` configs (up to `+103,687` B on `1000node_cap8000`).

## 2. `mathpy@eeea77e0` Queue `#6–#15` (`points_weight == 0.0`)

Audited live with balanced-paren `CAT(0)` regex (`yaml_pdf_count: 199`, `contents_pdf_count: 748`, `28` PDFs: `13 YC / 15 -C / 0 Y- / 0 --`): `099` (edit-distance distortion), `134` (generalized star height ≤ 3), `350` (Yau nodal bounds), `052` (tangent splittings), `113` (perfect-matching counting/entropy), `157` (Colin de Verdière / coloring), `266` (MUBs in dim 6), `269` (Laughlin gap), `281` (QAOA on SK — `base_toolkit_mapping: ["M06", "M17"]`, distinct from `M33`'s `227.md` SK 3-spin core), `379` (Euclidean tensor geometry). All 10 have `formalized_in: []` and `queued_for: ["M34 (Cycle 7 candidate — subject to scope review)"]`.

## 3. Cycle 7 Plan (`M34 v0.12.0` + `Phase 16`)

1. **`Phase 16` (`orchestrator/lazy_noflush_cone_scheduler.py`)**: Directly combine **NO upfront root prefix chunk** (keeping `lazy_root_cone`'s short root residency!) + **zero premature cross-cone chunk flush** + **random-seed multi-trial shuffled evaluation** (`5 seeds × 4 DAG sizes`) to measure true name-invariant Pareto dominance on peak RAM, chunk count, and cross-edges!
2. **`M34` (`v0.12.0`, Lean 4.36.0 literal `[]`)**:
   - Formalize finite combinatorial/algebraic cores from top Cycle 7 `mathpy` queue `#6–#15` families (`266.md` dim-6 MUB Fourier/Hadamard orthogonal frame constraint, `281.md` discrete SK QAOA finite-graph energy bound complementing `M33.mathpy_227`, `157.md` small-graph Colin de Verdière / clique-minor coloring witness, `113.md` bipartite matching permanent / Birkhoff polytope exact entropy inequality, `134.md` finite-monoid star-height witness);
   - Upgrade `M33.mahler_simplex_vs_cube_n_dim_ratio_step` to include the **symmetric vs nonsymmetric equality characterization & `n`-dim `L_1` cross-polytope `2^n / n!` duality**;
   - Upgrade `M33.mathpy_238` from 4-card (`k=2`) to **8-card (`k=4`) 3-step exact marginal uniformity** via pure kernel computation (`[]`).
3. **5-agent independent read-only adversarial verification → `5/5 PASS` (R1 `4/5`, `#4` R2 `PASS`)** + Wave 6 cross-review fixes (`cone_desc_mask` incremental bitmask `C=200` `0.0265s`, `41/41` Phases 10–15 tests OK, `7/7` under `python -O`; **automated same-model AI review, not external human peer review**; archived: [`results/phase15_5agent_adversarial_audit.json`](../results/phase15_5agent_adversarial_audit.json) `4442f1f21bee813ab1956df0009152e5255067f0967b6a32959364870d108ff7`; preserves `goldbach-proofs`, `finite-simple-group-obstruction-forcing`, and `datasets/problem_contour_ledger_v1.jsonl` untouched).
