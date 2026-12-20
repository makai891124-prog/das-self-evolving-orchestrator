# A failed checker can suggest what to change

The earlier [v11 policy](../autonomy/TRACE.md) failed on 39 trees where a reshuffle had worked. We recovered all 645 paired inputs, their random draw order and every accepted or rejected exchange. All 589 earlier successes matched the archived certificates. The 39 regressions involved 684 attempts following the initial state. There were 302 repeated states, including 294 rejected moves. These counts overlap. A repeated state is a diagnostic, not proof of a local optimum.

## What the machine supplied

* A local Qwen2.5-Coder-7B-Instruct Q4_K_M from our [HF council manifest](https://huggingface.co/makai891124/HyperWorld-MultiSage-Council-v1.2/blob/138c1fbce232b63e37ea59413b88cc8b36647b92/council_manifest.json) generated functions for validation, motion, scoring, restart and size estimation. See [42 retained prompts and outputs](generations.json). The original binary has SHA-256 509287f78cb4d4cf6b3843734733b914b2c158e43e22a7f4bf5e963800894d3c. We used the local orchestrator inference client and GPU lease. The release replays these generations without downloading the model.
* The first two validators forgot the vertex condition. After a counterexample the model inferred a sum array and distinctness check. It passed 588 training checks, but allocated one more entry than the number of edges. Two disjoint edges expose the problem. Four retries on an earlier harness defect are excluded. The generator itself tried to duplicate the second label of a one-edge input. A regression test covers that defect.
* Unprompted attempts to infer sizes failed. Codex then named the missing quantity explicitly. The local model supplied the successful size expression. Replacing all identical expressions broke the label-range check. [Site-specific synthesis](induce.py) considered 117 edits and retained two that fit the development checks. The program selected the shorter rendering, independently compared all 911 label permutations of the non-isolated atlas graphs on 2–4 vertices, and extracted a five-level signal from numeric comparisons.
* The input domain is a finite simple undirected graph without isolated vertices, numbered consecutively starting at zero, with edges sorted lexicographically and the lower endpoint first. The arithmetic model is restricted to positive integer labels. The interpreter has collection, integer and step limits. It interprets a small Python subset with different semantics in some cases, including eager generators. This is a research replay of reviewed data. Do not run untrusted programs in it.

## Choosing when to leave a search

[Trace instrumentation](program.py) records which label reads contribute to repeated values at the failed cardinality test. The focus operator starts an exchange at one such read. An alternative operator bank was obtained by probing generated functions on positional inputs. On size 10, three programs yielded 18 distinct nonidentity permutations. Their pure search underperformed the incumbent. The successful route uses the prior swap primitive and new trace-based targeting.

Training compared six methods on the 105 cases on which at least one prior policy had failed. It then compared escape operators and stagnation lengths and all eight acceptance rules. The selected exit occurred after two evaluations without a new best score. The 105-case performance rose from 95 to 98 to 98. The third round did not beat the second. On all 645 cases the intermediate policy recovered 38/39 at the cost of 15 formerly successful inputs.

When an exit fires, the summit method previews eight moves without querying the predicate. Each input accumulates a decaying weight from its participation in a failed comparison. Proposals are ranked by unseen status and mean weight on changed inputs with an optional novelty bonus. [Calibration](frozen.json) on 1,301 **previously exposed** trees of order 13 selected zero carryover and zero bonus. It kept the current failure signal and discarded older weights. The chosen rule solved 629/645 historical cases, recovered 36/39, gained 16/17 shared failures and lost 12 previously successful cases. See [all changes](diagnosis.json). Cases 11.1, 11.2 and 12.220 still require the earlier shuffle witness.

## External evaluation

The [frozen file](frozen.json) had SHA-256 `52c974869bdad8dd393ff77ef181b9102c5d733b51e445388cbe15845e93ecd7` before downloading the external inputs. This was a local freeze, without independent preregistration. We used [Brendan McKay's tree census](https://users.cecs.anu.edu.au/~bdm/data/trees.html) and [connected graphs](https://users.cecs.anu.edu.au/~bdm/data/graphs.html). The test includes all 3,159 trees of order 14 and a seeded sample of 512 of the 11,117 connected graphs of order 8. One random initial labeling per graph. The graph corpora come from a third party. Our protocol and random labeling are local.

| Policy | Trees solved | Calls | Connected graphs solved | Calls |
|---|---:|---:|---:|---:|
| Old nonworsening exchange | 2,811 | 30,936 | 511 | 1,219 |
| Whole shuffle | 2,655 | 30,007 | 511 | 1,031 |
| Target failed inputs | 3,100 | 19,850 | 512 | 1,044 |
| Add the learned exit | 3,067 | 21,801 | 511 | 1,047 |
| Preview, 0.7 carryover and 0.5 novelty | 3,107 | 19,804 | 511 | 1,050 |
| Frozen choice | 3,106 | 19,548 | 512 | 1,072 |
| Old with twice the budget | 3,103 | 34,776 | 512 | 1,221 |
| Old then frozen on failure, twice the budget | 3,140 | 34,184 | 512 | 1,222 |

One budget is three times the size of the larger bipartition, or three times half the order rounded up for nonbipartite graphs. Calls charge every checked proposal and initial state. Training, generating candidates, trace collection and independent certificate checks have extra costs. Fewer predicate calls do not imply a wall-clock speedup. A nonzero memory setting solved one more tree than the frozen selection and one fewer eight-vertex graph. There is no consistent winner between those two.

[The gate](gate.py) refuses direct replacement because 34 previously successful external trees regressed. It permits a second budget on failure. This post-test decision is specific to these benchmarks. The [witnesses](certs.json) and [regressions](regressions.json) can be replayed from the source files in the exact pinned order. No universal graph theorem follows from finite witnesses. No model weights, autonomous service settings or third-party account privileges were modified.

## Replay

Use Python 3.10 or 3.12 with NetworkX 3.4.2, running from the repository root. The full replay downloads the two public data files into a supplied cache after rebuilding the policy. It checks the two file digests, all performance totals, 3,618 successful label sequences and 34 regression records. No credentials are needed. The first 3.12 run omitted three pairs of parentheses around tuple targets when rendering Python code. The replay checks syntax trees before comparing the remaining fields exactly. A changed return value is a negative control. The original frozen artifact is unchanged.

```sh
python -B -m unittest discover -s tests -p test_summit.py -v
python -B -m proofloop.summit.replay graph-cache
python -B -m proofloop.summit.gate
lean +leanprover/lean4:v4.36.0 proofloop/summit/Certificates.lean
```

The [Lean file](Certificates.lean) checks the 39 original finite tree assignments using reduction, 36 from the selected policy and three from the older shuffle. Each statement is a Boolean equality with an axiom report. Codex supplied this independent specification, the NetworkX reference, bounded interpreter, template-free model requests followed by targeted hints, program edits, search comparison framework, trace attribution and potential formula. These experiments show constrained repair and transfer. They do not establish independent creation of the trusted verifier or a general-purpose search environment.

Separately, [LeftToSolve PR 329462](https://github.com/lefttosolve2/open-math-agents/pull/329462) contributes a shorter proof of a different bipartite graph result. The original solver retains first credit. Its upstream check and any platform score are separate from the experiments here.
