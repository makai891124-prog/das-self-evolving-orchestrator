# Which parts of a mathematical search can repair themselves?

**Follow-up study** [A graded objective inferred from traces, a frozen transfer test and 1,220 checked assignments](TRACE.md). The 1,600 cases below have since been reused as replay data.

This is a finite experiment on the [LeftToSolve reduction](https://github.com/lefttosolve2/open-math-agents/pull/329214) and the bipartite subproblem of [an independently formalized theorem](../multipartite/README.md). It gives no new witness to the reduction and no competition credit.

## Replay

From the repository root use Python 3.10 or newer with NetworkX 3.4.2. The first cycle writes one receipt to a fresh directory. Repeating with identical inputs verifies it and reports a duplicate. No scheduled worker, credentials, uploads or inference service are needed.

```sh
python -B -m unittest discover -s tests -p test_autonomy_v11.py -v
python -B -m proofloop.autonomy.cycle replay --large
python -B -m proofloop.autonomy.cycle replay --large
python -B -m proofloop.autonomy.horizon
```

The last command is a separate optimization study using NumPy and SciPy (local SciPy 1.15.3). The optional UCB baseline uses a sibling checkout of [our classical router](https://github.com/makai891124-prog/das-unified-ql-agi/blob/1d0dc0fd07e265e4be579ceef65ea5d1442bfc38/das_ql_agi/quantum_core/amplitude_router.py) with a pinned file hash. Without this checkout the UCB row is skipped.

## Origin and limits of autonomy

We used the coding model from our [HF council manifest](https://huggingface.co/makai891124/HyperWorld-MultiSage-Council-v1.2/blob/138c1fbce232b63e37ea59413b88cc8b36647b92/council_manifest.json), Qwen2.5-Coder-7B-Instruct Q4_K_M (GGUF SHA-256 509287f78cb4d4cf6b3843734733b914b2c158e43e22a7f4bf5e963800894d3c), via the local inference stack. See [23 sample fingerprints](seeds.json) and [five selected generations](model_samples.json). Model text is data. The replay uses [reviewed fragments](proposed.py) and exercises the decision process after generation.

Codex supplied prompts with progressively stronger hints, the restricted transformations, extraction and execution infrastructure, the independent mathematical specifications, held-out tests and the Lean proof. The model supplied incomplete predicates and proposals. Within this space the program detects counterexamples, synthesizes combinations, changes evaluation difficulty, compares search policies, recovers discarded moves and rejects regressions. The evidence does not establish unsupervised invention of the search language or its ground truth.

## Repaired filters

* The proposed membership check misses the square 4 modulo 3. A periodic but vacuous test on the square of the input also fails the usefulness gate. The retained predicate tests the residue of the input itself. An independent odd-increment construction checks residue masks. Unknown denominator inverses bypass filtering.
* Four mixed expressions are extracted from the frozen [reduction](reduction.lean). Compatibility rows become bitsets. Finalists receive exact integer square tests. The samples use rational offsets from primitive triples with bounded individual hypotenuses. This finite search does not cover arbitrary triples.
* A saturated comparison at 18,000 triggered a harder comparison at 50,000. The 20-choose-5 space has 15,504 states. Exact enumeration audits the optimum of 10 surviving pairs against the prior 153. Local, inverted, restart and peak search each reached it on 4/12 runs. Uniform sampling scored 0/12. The query cap was 320. Local search used a median 269 queries.
* On 1,834,692 pairs with **both** hypotenuses in (50,000, 95,000], the proposal [107, 131, 163, 179, 191] leaves 12 candidates versus 102 with the initial five filters. Both agree with direct enumeration. The accepted sequence leaves 7,007 of 905,430,060 pairs through one million, with zero exact hits. A smaller survivor set measures work saved at the final test, not the chance of finding a proof. [Local timings](timing.json) exclude learning. The previous C++ scan does extra LCM accounting.

## How failure changes a policy

The two incomplete graph predicates check complementary properties. Four distinguishing examples isolate their conjunction on 1,488 small grids. The learned horizontal move raised coverage from 57 to 66 on 66 training sizes. On 969 later sizes it solved 969 with 2,137 evaluations. Random swaps solved 967 with 1,377. The unchecked starting construction passed 898.

The first pass on the external NetworkX graph atlas solved 9/11 qualifying complete bipartite shapes. After observing both failures, the program rediscovered vertical moves and split on row count. Its 11/11 is a **replay**. On 800 randomized grids this replacement gains 7 and loses 228. It was rejected. A second experiment only invokes the alternative on failure. A pilot with a budget of three times the column count gained 17/800. On a new synthetic stress set the same cap gives the following [decisions and costs](receipt.json).

| Policy | Solved out of 1,600 | Predicate calls |
|---|---:|---:|
| Incumbent | 993 | 17,863 |
| Backup after failure | 998 | 25,138 |
| Uniform random swaps | 1,185 | 22,440 |

The backup was also declined. Random label permutations are synthetic tests. The atlas is a third-party collection of shapes, not a concealed test server.

## A view from the summit

Ascending the negative objective exactly reproduces descent here. We checked all 80 paired trajectories. An extra source of information is necessary. After local steps stall at a fine scale, 48 unqueried positions compete for one evaluation. Each observation receives mass exp(−(value − best)/(standard deviation + ε)). A density-normalized inverse-square kernel estimates nearby quality. Adding 0.7 times the nearest observed distance rewards exploration. The evaluation budget includes every queried restart.

| Median best loss after 160 evaluations over 20 seeds | Potential plus distance | Random restart |
|---|---:|---:|
| Rastrigin | 6.482044 | 2.014675 |
| Ackley | 0.019146 | 0.014953 |
| Himmelblau | 0.000637 | 0.000845 |
| Rosenbrock | 0.295163 | 0.280513 |

The combined method improved one median out of four. Keep it experimental. [Full paired records](landscapes.json) also include SciPy differential evolution, distance alone, potential alone and UCB action routing. Related approaches include [basin-hopping](https://arxiv.org/abs/cond-mat/9803344) and [GP-UCB](https://arxiv.org/abs/0912.3995). The distance term is a heuristic with no calibrated uncertainty or global optimality guarantee.
