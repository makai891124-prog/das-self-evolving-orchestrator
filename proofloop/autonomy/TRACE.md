# Distilling a search objective from a failed predicate

## What happened after the 998/1,600 failure

The original replacement failed on 228 of 800 former successes. Its fallback still trailed random swaps on a separate 1,600 permutations. We kept the critic, restricted mutations to permutations of occupied entries, then recorded the flat integer lists in the return frame of the reviewed model fragment `sum_check`. The two model fragments combined in v11 provided binary targets on the 800 earlier complete grids. No generated code is executed.

[Distillation](trace_search.py) compared 45 equality tests formed by pairing simple statistics of each available list and of their concatenation. Exactly one agreed with all labels. It measures the difference between the combined length and the number of distinct values across the two lists. Its magnitude provided five levels of feedback. This expression only characterizes success **within a permutation domain**. Swapping occupied entries preserves the edge labels. The independent final check creates a weighted graph, validates the bijection, and checks all weighted degrees for uniqueness.

We enumerated the eight accept/revert rules for worse, equal and better scores and a full reshuffle. On 800 permutations, three policies tied with perfect coverage. Reshuffling won by cost. [The curriculum](curriculum.py) responded to the tie by doubling the longer dimension on 192 fresh grids. Swapping with acceptance of ties and improvements then won 192 to 189. The new policy was [frozen](policy_frozen.json) before evaluating any of the groups below. The SHA-256 after LF normalization is `13ed98c1f2f2e4811c35ed6d46af455928d28e231fb23dac5d787d8490711116`.

## Transfer results

Each run starts with the same random edge permutation for a given case. One evaluation for the initial state and every attempted mutation count against a cap of three times the larger side. A successful label assignment is checked separately. A failed attempt means its budget expired.

| Source | Cases | One swap from start | Random walk | Reshuffle | Nonworsening swaps |
|---|---:|---:|---:|---:|---:|
| Previously unused connected bipartite atlas graphs excluding complete bipartite graphs | 59 | 54 | 54 | 56 | 56 |
| Trees of order 8–12 meeting a desk hypothesis | 645 | 496 | 555 | 579 | 589 |
| Other trees of the same orders | 317 | 221 | 247 | 278 | 285 |
| Synthetic minimum degree at least 15 | 153 | 145 | 153 | 153 | 153 |
| Synthetic two-row complete bipartite | 144 | 2 | 2 | 2 | 137 |

The first two columns of algorithms differ in whether they undo each failed swap. The [full report](transfer.json) includes costs and paired disagreements. For example the tree target has 49 gains and 39 losses relative to reshuffling. [All 1,220 second-policy witnesses](edge-labels.json) are stored in sorted undirected edge order with the smaller endpoint first. Cases are regenerated using NetworkX 3.4.2. The atlas is third-party data. The tree enumerator is third-party software. The initial permutations, dense graphs and long rectangles are generated here. No hidden server evaluated these finite tests.

## Testing the proposed potential

Only after the first evaluation did we move those cases into the archive. Each shape (rows, columns, occupied cells) records paired differences in coverage and cost. A softened inverse-square kernel weights each shape in log coordinates. The preference includes a normalized cost discount of 0.1. The [router](route.py) chooses a method **before** observing any new score. These design choices came from Codex.

| New input | Cases | Reshuffle | Nonworsening | Archive | Calls for the three policies |
|---|---:|---:|---:|---:|---|
| Order 13 trees meeting a desk hypothesis | 664 | 596 | 601 | 601 | 4,708 / 5,353 / 5,353 |
| Other order 13 trees | 637 | 542 | 567 | 567 | 5,998 / 6,020 / 6,020 |
| Synthetic dense unequal sides | 96 | 96 | 96 | 96 | 141 / 340 / 141 |
| New synthetic rectangles | 144 | 81 | 144 | 144 | 12,591 / 6,484 / 6,484 |

The archive matched the second policy's coverage, saving 199 evaluations on dense inputs. Routing overhead and building the archive are excluded from these counts. The old 1,600 permutations, now **replay only**, yielded 1,586 / 1,595 / 1,595. This was a single seeded initial assignment per tree. No blanket promotion is justified. The [Goldbach desk](https://www.goldbach.tech/problems/antimagic-graphs/) asks for general Lean proofs about three tree families and about bipartite graphs of minimum degree 15. Finite witnesses solve neither universal obligation.

## Replay

Use the environment in [README](README.md) and run from the repository root.

```sh
python -B -m unittest discover -s tests -p 'test_autonomy*.py' -v
python -B -m proofloop.autonomy.curriculum
python -B -m proofloop.autonomy.transfer
python -B -m proofloop.autonomy.route
```

The tests regenerate both policies and verify every public certificate, including negative controls. CI separately recomputes all first and second test reports. Codex designed the finite feature and move languages, the permutation constraint, tie escalation, graph encoding, external checker and routing formula. Within these bounds the program inferred a graded objective, selected the transition rule and switched between tools. No model weights were updated.
