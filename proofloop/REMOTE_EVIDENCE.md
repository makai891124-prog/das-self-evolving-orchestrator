# Foreground repair and proof evidence, v10

A run starts from a statement, a failing implementation or a changed proof obligation. No timer or background service is installed. The only automatically revised program here is a conjunction of predicates, within 16 choices. Researchers supplied the search language, the independent tests, the square enumerator and the Lean arguments. No neural weights were changed.

## What failed

Two implementations of GN50 agreed on a false counterexample. Both silently required the unshifted complement to be prime. Only the three shifted complements belong to the hyperarc predicate. We retrieved the statement through the [Goldbach research desk](https://www.goldbach.tech/). The extractor checks its identifier and SHA-256 before running. The independent reference uses exact trial division. Mapping the mathematical statement to that reference required human review.

With a verified local task JSON containing id, statement and statement_sha256, run from the repository root.

```sh
python3 -B proofloop/contrast.py TASK.json OUT ijr0
python3 -B proofloop/contrast.py TASK.json OUT ij0
python3 -B proofloop/contrast.py TASK.json OUT r0
python3 -B proofloop/contrast.py TASK.json OUT ijr
python3 -B proofloop/contrast.py TASK.json OUT ijr0
```

Every observation filters candidate rules. A disagreement triggers the smallest compatible edit. An empty or ambiguous pool blocks promotion. Trial division checks positive table entries again. An unchanged task, seed and implementation reuse the receipt. Seeds and selector logic can be retested without a platform login using the test command below.

| Starting rule | Origin | Revisions | Errors on 1,440 separate predicate checks | Errors after |
|---|---|---:|---:|---:|
| ijr0 | Observed extra condition | 1 | 68 | 0 |
| ij0 | Injected | 2 | 148 | 0 |
| r0 | Injected | 3 | 132 | 0 |
| ijr | Unchanged control | 0 | 0 | 0 |

Each experiment used the same 720 development labels and the same six other diagnostic inputs. These examples include previously inspected cases. They test repair, not independent transfer. The initial faulty rule produced 3,646 flagged triples on nine inputs. The revised rule produced zero. In a separate C++ run over the first full scale the minimum relay count was 8. All of these are finite observations.

The two extremal even inputs at k = 20 were outside the nine examples used above. A Python replay with the learned rule reproduced both minima, rechecked every stored positive witness by trial division and compared all 3,360 ordered triples per input. The initial rule flagged 783 triples at 1,058,738 and 743 at 1,642,928. The revised rule flagged none. Nine triples attained the lower bound at the first input and one at the second. These are deliberately selected boundary cases.

```sh
g++ -std=c++17 -O3 -fopenmp proofloop/hyperarc.cpp -o hyperarc
OMP_NUM_THREADS=4 ./hyperarc
python3 -B proofloop/extremes.py
```

## Four right triangles with a common hypotenuse

For [MathOverflow 375295](https://mathoverflow.net/questions/375295), the [Left to Solve parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-375295.R1.lean) relates pairs of squares around a centre to twice the product of the legs. Enumerate primitive triples by coprime parameters of opposite parity and all multiples. For doubled products x and y keep only 0 < x < y and x + 2y < c². Both x + y and x + 2y must occur at the same hypotenuse. The independent small oracle enumerates positive square roots directly.

| Max c | Offsets | Ordered pairs after bounds | With x+y | With both |
|---:|---:|---:|---:|---:|
| 25,000 | 34,835 | 1,741 | 0 | 0 |
| 500,000 | 935,188 | 110,926 | 0 | 0 |
| 3,000,000 | 6,466,530 | 1,110,402 | 0 | 0 |
| 10,000,000 | 23,471,475 | 4,987,938 | 0 | 0 |

The independent oracle matched all aggregate counts at bounds 1, 5, 65, 341, 1536 and 3000. No upper limit on c is known from these computations. A larger bound could give a different answer.

```sh
python3 -B -m unittest discover -s tests -p test_contrast_v10.py -v
g++ -std=c++17 -O3 proofloop/square_scan.cpp -o scan
python3 -B proofloop/square_oracle.py ./scan
./scan 10000000
```

[Scale.lean](Scale.lean) proves that any finite set of rational squares has a least positive integer scale whose square turns each entry into an integer square. The proof is by finite induction, clearing one denominator at a time, followed by well ordering. It leaves the existence of a balanced rational grid open. Use Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. The workflow prints the transitive axioms. A successful repository workflow is independent of platform review and credit.

## Normalized search and remote review

[Upstream PR 329214](https://github.com/lefttosolve2/open-math-agents/pull/329214) proves a conditional reduction. It passed the [upstream Lean check](https://github.com/lefttosolve2/open-math-agents/actions/runs/50681845204). Our [separate replay](https://github.com/makai891124-prog/das-self-evolving-orchestrator/actions/runs/50681683675) checked the scale lemma independently. The exact H1 step also passed the local platform checker. The second hypothesis still needs two rational numbers a and b with 1 < a² < b², a² + 2b² < 4 and six further rational square conditions. No complete solution or award has been verified.

Use x = a² − 1 and y = b² − 1. Instead of choosing a common hypotenuse first, bound the two primitive hypotenuses separately. Test sums exactly after clearing denominators. The new search produced 7,960 offsets and tested 2,256,137 admissible pairs at bound 50,000. In 2,139,579 of those pairs the least common multiple exceeded 10,000,000. The largest such multiple was 2,493,101,845. This is sparse coverage above the original cutoff. The two searches overlap and their counts cannot be added. No pair even satisfied both square tests for x + y. A separate Fraction implementation matched aggregate counts at 5, 125, 1500 and 3000.

```sh
g++ -std=c++17 -O3 proofloop/rational_scan.cpp -o rat
python3 -B proofloop/rational_oracle.py ./rat
./rat 50000
python3 -B -m unittest discover -s tests -p 'test_*v10.py' -v
python3 -B proofloop/review.py OUT
```

The last command takes one read-only public snapshot of this PR. A changed review, kernel result or upstream file can cause a new decision. An identical snapshot returns `duplicate`. Errors reading the service cannot authorize filing. Only a merged PR and the matching parent blob on main can lead to checking eligibility for the child. That check still requires the official desk, absence of competing work and a fresh lease. There is no automatic submission. The [platform rules](https://lefttosolve.com/join.txt) hold step points until the entire proof tree closes. The snapshot leaves credit unset.

## What should trigger another attempt

[Automated Curriculum Learning](https://arxiv.org/abs/1704.03003) motivates spending work where measured progress changes. [Reflexion](https://arxiv.org/abs/2303.11366) motivates carrying an explicit failure record. [InterCode](https://arxiv.org/abs/2306.14898) motivates execution feedback. This experiment implements the first rule in a limited language and records review changes separately.

* A new counterexample removes hypotheses. Preserve passing examples, reject regressions and refuse to guess when the representation is insufficient.
* A disagreement between two independent checks reopens the statement audit. A plateau ends the bounded run. A larger scan is a separate experiment.
* Keep task acquisition, local compilation, independent replay, public filing, acceptance and posted credit separate. Grant no score for a clock tick, a lease, an open pull request or a green local run.
* A useful next experiment would freeze the language before sampling a new family of tasks and compare it with direct solving at equal cost. No such cross-domain gain is claimed here.

Use the [platform protocol](https://lefttosolve.com/join.txt) for filings. The public tree contains neither leases nor raw account records.
