# Phase 17 / Cycle 8 Report — Adaptive Flush Threshold `θ` Sweep, Fixed-Cone False-Sharing Proof, `mathpy` Queue `#26–#30` (`30/30` Complete) & 29-Repo Drift

- **Scheduler**: [`orchestrator/adaptive_flush_cone_scheduler.py`](../orchestrator/adaptive_flush_cone_scheduler.py) (`adaptive_flush_cone_skyline_pack`, `run_phase17_adaptive_flush_sweep`)
- **44-config sweep receipt** (`sort_keys=True`, excl. `receipt_sha256`): [`results/phase17_adaptive_flush_sweep.json`](../results/phase17_adaptive_flush_sweep.json) (`receipt_sha256`: `5e736c820c09ef9a2a166f539da1af7af24a2e2abd079ff8bc2b081eb01cae07`, `theta_0_4_cf_equals_lazy_canonical: true`, `points_weight == 0.0`)
- **`mathpy@eeea77e0` queue `#26–#30` audit** (`sort_keys=True`, excl. `receipt_sha256`): [`results/phase17_mathpy_q26to30_scope_audit.json`](../results/phase17_mathpy_q26to30_scope_audit.json) (`yaml_pdf_count: 199`, `contents_pdf_count: 749` = `748` `preprints/*.pdf` + `1` `overview.pdf`, `5` PDFs: `4 YC / 1 -C / 0 Y- / 0 --`, `points_weight == 0.0`, `receipt_sha256`: `e8a6a08ca69a60165f6d49b1ef10298288f97aaf4cda42e11ab708a5ff1e42ef`)
- **29/29 GitHub repo drift check** (`sort_keys=True`, excl. `receipt_sha256`): [`results/phase17_29repo_drift_check.json`](../results/phase17_29repo_drift_check.json) (`29/29` checked, `drifted: ['das-mathpy-universal-toolkit', 'das-self-evolving-orchestrator']`, `points_weight == 0.0`, `receipt_sha256`: `55d63246cdb152659b37389d71e3b75f48a162de69dcce06432653256f318f3f`)
- **5-agent adversarial review**: **`5/5 PASS`** (`0 Critical, 0 Moderate`; original joint Cycle 8 audit: Agents 1–4 R1→R2, Agent 5 R1 PASS; followed by independent Wave 8 PR review fixes, post-Wave-7 sweep regeneration, **`45/45` CPU tests OK** excl. `test_phase11_cycle2.py` / **`52/52`** incl. `test_phase11_cycle2.py`; [`results/phase17_5agent_adversarial_audit.json`](../results/phase17_5agent_adversarial_audit.json), `receipt_sha256: 1f40f6046f18db9a2fc5fcc4068937562026531fc0059b1670c2660e868527d1`; automated same-model AI review, not external human peer review).

## 1. Controlled 44-Config Adaptive Flush Threshold `θ = p/4` Sweep (`cap = 12000`, 5 Seeds `phase17_s1..s5` + Canonical)

Exact integer flush trigger: `flush_num == 0 or (cur_bytes > 0 and cur_bytes * flush_den > flush_num * max_chunk_bytes)` (zero float rounding; `1 <= flush_den <= 1000`). Note: `cf` (`cone_first=True`) pre-flushes an unfit non-empty chunk before scoring `cur_chunk_set`, whereas `ff` (`cone_first=False`) defers `_finish_chunk()` until after picking — **both modes still prefer fitting nodes ahead of `in_same_cone`**, so `cf` vs `ff` isolates pre-flush vs deferred-flush stale-`cur_chunk_set` scoring rather than pure `in_same_cone`-before-`fits`.

### 1.1 Shuffled 5-Seed Family Means (`1000node_16cone` Highlights & All 4 Families)

| DAG Family | Method | Mean Peak (B) | Min Peak (B) | Max Peak (B) | Mean Chunks | Mean Cross |
|---|---|---:|---:|---:|---:|---:|
| `100node_5cone` | `lazy` (`θ=0/4, cf`) | 80,294.6 | `75,154` | `88,910` | `15.40` | `89.60` |
| `100node_5cone` | `theta_1_4_cf` | 80,295.2 | `75,154` | `88,910` | `15.20` | `89.40` |
| `100node_5cone` | **`theta_2_4_cf`** | **78,664.4** | `75,154` | `80,756` | **`15.00`** | **`89.40`** |
| `100node_5cone` | `theta_4_4_cf` | 79,707.8 | `77,043` | `80,756` | `15.00` | `91.20` |
| `100node_5cone` | `packed` | 84,829.0 | `76,616` | `100,452` | `15.00` | `94.80` |
| `100node_5cone` | `lazy_noflush` | 86,103.8 | `77,467` | `102,504` | `15.00` | `109.20` |
| `200node_8cone` | `lazy` (`θ=0/4, cf`) | 121,715.0 | `98,191` | `142,112` | `35.80` | `195.40` |
| `200node_8cone` | `theta_0_4_ff` | **121,246.6** | `101,486` | `138,360` | `36.00` | `195.40` |
| `200node_8cone` | `theta_1_4_cf` | 128,258.0 | `113,369` | `144,977` | `32.40` | `195.60` |
| `200node_8cone` | `theta_2_4_cf` | 130,377.6 | `114,695` | `145,629` | `31.40` | `196.20` |
| `200node_8cone` | `theta_4_4_cf` | 138,131.0 | `105,786` | `159,908` | `30.00` | `198.60` |
| `200node_8cone` | `packed` | 124,335.8 | `101,292` | `147,289` | `31.00` | `201.40` |
| `200node_8cone` | `lazy_noflush` | 123,432.6 | `114,878` | `137,392` | `30.20` | `218.20` |
| `500node_12cone` | `lazy` (`θ=0/4, cf`) | **215,982.6** | `187,965` | `247,627` | `81.60` | `478.60` |
| `500node_12cone` | `theta_1_4_cf` | 228,126.8 | `202,346` | `268,037` | `73.60` | `479.80` |
| `500node_12cone` | `theta_2_4_cf` | 234,877.4 | `225,791` | `261,374` | `70.40` | `484.00` |
| `500node_12cone` | `theta_4_4_cf` | 241,416.0 | `218,552` | `259,872` | `67.60` | `487.40` |
| `500node_12cone` | `packed` | 232,361.2 | `206,175` | `250,239` | `68.40` | `504.20` |
| `500node_12cone` | `lazy_noflush` | 257,131.6 | `247,414` | `263,060` | `68.00` | `556.40` |
| `1000node_16cone` | `lazy` (`θ=0/4, cf`) | **293,046.6** | `269,871` | `326,833` | `155.80` | `891.00` |
| `1000node_16cone` | `theta_0_4_ff` | 300,804.0 | `279,236` | `320,577` | `156.40` | `900.20` |
| `1000node_16cone` | **`theta_1_4_cf` (Pareto knee)** | 296,965.2 | `270,949` | `322,912` | **`144.00`** | `894.60` |
| `1000node_16cone` | `theta_2_4_cf` | 312,405.4 | `285,450` | `346,659` | `140.20` | `906.60` |
| `1000node_16cone` | `theta_2_4_ff` | 323,100.0 | `295,363` | `354,694` | `139.80` | `917.80` |
| `1000node_16cone` | `theta_3_4_cf` | 321,646.8 | `270,597` | `353,532` | `137.80` | `919.80` |
| `1000node_16cone` | `theta_4_4_cf` | 328,056.6 | `285,071` | `369,846` | `136.60` | `928.00` |
| `1000node_16cone` | `theta_4_4_ff` | 327,820.4 | `286,358` | `354,428` | `136.60` | `935.60` |
| `1000node_16cone` | `packed` | 311,178.6 | `283,220` | `342,070` | `137.20` | `937.40` |
| `1000node_16cone` | `lazy_noflush` | 312,606.2 | `297,420` | `330,684` | `137.00` | `1018.40` |

### 1.2 Key Findings (All Wins, Losses & Controls Reported Honestly)

1. **`θ = 1/4, cf` is the `1000n` Pareto Knee (post-Wave-7 sweep)**: adds only **`+1.34%` (`+3,918.6` B)** mean peak RAM over `lazy` (`296,965.2` vs `293,046.6`), while capturing **`61.46%` (`61.5%`)** of the total chunk reduction (`(155.80 − 144.00) / (155.80 − 136.60) = 11.80 / 19.20`), beating `packed` by **`-14,213.4` B** and post-Wave-7 `lazy_noflush` by **`-15,641.0` B** (`-123.8` cross edges). Post-Wave-7 Pareto frontiers: `200n` drops `packed` & `theta_3_4_cf`; `1000n` adds `lazy_noflush` (`['lazy', 'theta_0_4_cf', 'theta_1_4_cf', 'packed', 'lazy_noflush', 'theta_4_4_ff']`).
2. **Pre-flush (`cf`) beats deferred-flush stale-chunk (`ff`) scoring across ALL 3 tested thresholds** (`20` shuffled configs): `θ=0/4`: `11–7` (`2` ties); `θ=2/4`: `13–4` (`3` ties); `θ=4/4`: `11–6` (`3` ties). *(Clarification: both branches put `fits` ahead of `in_same_cone`, so this measures pre-flush clearing of `cur_chunk_set` vs deferred-flush stale-`cur_chunk_set` scoring; also `lazy_noflush` vs `theta_4_4_cf`/`ff` is a multi-factor scheduler difference in cone re-evaluation and ranking keys.)*
3. **Fixed-Cone Tie-Break Control (`cNN_*` preserved; removes `n_<10hex>` relabeling)**: `1000n` mean peak climbs overall — with a local dip at `θ=2/4 cf` (`335,324.6` B vs `341,875.2` B at `θ=1/4 cf`) — from **`310,608.2` B** (`θ=0/4 cf`) → **`341,875.2` B** (`θ=1/4 cf`) → **`335,324.6` B** (`θ=2/4 cf`) → **`353,015.4` B** (`θ=3/4 cf`) → **`368,522.0` B** (`θ=4/4 cf`, `+57,913.8` B) → **`414,927.4` B** (`θ=4/4 ff`, `+104,319.2` B), confirming false-sharing chunk lifetime coupling is **structural**, not a hashing/naming artifact! *(Caveats: `_pick_next_target_cone()` still breaks cone ties by canonical `cone_list[i]`, and `_tie_key(u)` also randomizes ties among pulled foreign-cone ready nodes.)*
4. **Honest Negative Finding (Seed Variance & Individual Peaks vs `lazy`)**:
   - `theta_1_4_cf` **loses** individual peak RAM to `lazy` on **`12/20`** shuffled configs (`3` wins, `5` ties; `chunks ≤ lazy` **`20/20`**). Higher thresholds degrade monotonically: `θ=2/4` (`15` losses), `θ=3/4` (`17` losses), `θ=4/4` (`17` losses).
   - `packed` (`311,178.6` B) narrowly outperforms post-Wave-7 `lazy_noflush` (`312,606.2` B, gap `-1,427.6` B) on `1000n` under `phase17_s1..s5` (`packed` wins `3/5` seeds: `s2: -21,826`, `s3: -25,119`, `s5: -15,970`; `lazy_noflush` wins `2/5`: `s1: +44,650`, `s4: +11,127`), illustrating realistic seed variance.

## 2. `mathpy@eeea77e0` Queue `#26–#30` (`30/30` Top-30 Audit Complete; `points_weight == 0.0`)

Note on `CONTENTS.md` count reconciliation: `phase13`/`phase15`/`phase16` counted `748` unique `preprints/*.pdf` manuscripts via regex `preprints/(?:[^\s)"'\`<>]|\([^\s()"'\`<>]*\))+?\.pdf`; `phase17` parses all markdown `.pdf` links (`749`), which equals those exact `748` `preprints/*.pdf` plus `1` `overview.pdf` (`bal - m13 == {'overview.pdf'}`, `m13 - bal == set()`).

| Rank | Family | Title | PDFs | Matrix | Formalized In |
|---:|---|---|---:|---|---|
| `#26` | `261` | Localization and delocalization in the Anderson model | `1` | `YC` | `[]` (Cycle 9 `M36` candidate) |
| `#27` | `280` | Unitary vertex operator algebras and conformal nets | `1` | `YC` | `[]` (Cycle 9 `M36` candidate) |
| `#28` | `287` | Isomorphism of the free group factors | `1` | `-C` | `[]` (Cycle 9 `M36` candidate) |
| `#29` | `295` | The Kadison–Ringrose cohomology conjecture | `1` | `YC` | `[]` (Cycle 9 `M36` candidate) |
| `#30` | `317` | Thomason model structures in all strict higher dimensions | `1` | `YC` | `[]` (Cycle 9 `M36` candidate) |

## 3. Cycle 9 Plan (`M36 v0.14.0` + `Phase 18`)

1. **`das-mathpy-universal-toolkit` `M36` (`v0.14.0`, zero-axiom `[]`, Grothendieck-`ZInt` + `evalIds_eq_of_sort`)**:
   - Formalize finite algebraic/combinatorial cores of the final 5 top-30 `mathpy` families (`261` discrete 1D/2D finite Anderson spectrum & diagonal disorder bounds, `280` finite VOA graded energy polynomial bound / Möbius conformal invariance, `287` free-group reduced-word / trace factor finite core, `295` bounded Hochschild 2-cocycle vanishing on finite matrix algebras, `317` strict 1-/2-globular identity / Thomason nerve finite core).
   - Advance `FSG` Abel separation to sixteenth-integer (`p = m/16`) or prove universal rational-exponent bridge lemma; prove strict Mahler inequality for simplex vs cross-polytope; formalize lifetime-aware chunk pinning lower/upper bound!
2. **`das-self-evolving-orchestrator` `Phase 18`**:
   - Fine-grained `θ` Pareto sweep (`θ ∈ {0.10, 0.15, 0.20, 0.25, 0.30}` with exact rationals `1/10, 3/20, 1/5, 1/4, 3/10`, 10 seeds) + **lifetime-aware chunk pinning** (only fuse Cone-B into Cone-A's open chunk if `remaining_lifetime_gap ≤ Δ`, targeting lower peak RAM than `lazy` *and* fewer chunks than `lazy`!).
   - Begin `mathpy` Queue `#31–#40` live scope audit (keeping `points_weight == 0.0`) + 29-repo drift check.
3. **5-agent independent read-only adversarial audit** → R1/R2 `5/5 PASS` (automated same-model AI review, not external human peer review) → stacked PRs.
