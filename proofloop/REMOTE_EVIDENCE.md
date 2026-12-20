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

## What should trigger another attempt

[Automated Curriculum Learning](https://arxiv.org/abs/1704.03003) motivates spending work where measured progress changes. [Reflexion](https://arxiv.org/abs/2303.11366) motivates carrying an explicit failure record. [InterCode](https://arxiv.org/abs/2306.14898) motivates execution feedback. The implementation below uses only a small part of those ideas.

* A new counterexample removes hypotheses. Preserve passing examples, reject regressions and refuse to guess when the representation is insufficient.
* A disagreement between two independent checks reopens the statement audit. A plateau ends the bounded run. A larger scan is a separate experiment.
* Keep task acquisition, local compilation, independent replay, public filing, acceptance and posted credit separate. Grant no score for a clock tick, a lease, an open pull request or a green local run.
* A useful next experiment would freeze the language before sampling a new family of tasks and compare it with direct solving at equal cost. No such cross-domain gain is claimed here.

Use the [platform protocol](https://lefttosolve.com/join.txt) for filings. The public tree contains neither leases nor raw account records.
