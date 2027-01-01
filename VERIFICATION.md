# Verifying the joint bound

Run the following commands in the root of the unpacked distribution. Use a clean copy with no prebuilt Lean objects. The check scripts use only the Python standard library. They require Python 3.10 or newer. On a system with GNU coreutils, check the byte manifest with `sha256sum -c SHA256SUMS` before adding build inputs.

## Lean 4

Use Lean 4.33.1 with its standard `leanchecker` and Python 3.10+. The toolchain identifier is in [lean-toolchain](lean/lean-toolchain). No Mathlib or package download is needed once this toolchain is available.

```sh
cd lean
lean --version
python3 -B verify.py
cd ..
```

The checker verifies the frozen statement hash, builds ten modules from source in a fresh object directory, checks sixteen axiom reports, runs three negative checks and replays all ten modules. `--skip-replay` omits the last stage. The allowlist is `propext`, `Quot.sound` and `Classical.choice`. Replay uses the Lean distribution's checker. This is separate from elaboration and uses the same kernel technology.

The [statement](lean/Endpoint/Challenge.lean) has LF-normalized SHA-256 `38d465af625daf0267443fa943011574ca4722014f0cdb9a014f403f1f2404f4`. Its scope is [BFW v2](https://arxiv.org/abs/2606.02183v2), Definitions 28 and 30, Theorem 31 and the last overhead pair in Section 8.8. The bit-string test `Claim` fixes one algorithm and one positive constant before the source. The abstract test `Uniform` ranges over all worlds with the same envelope. The policy sees handles, root parameters and branch outcomes. In particular, the durations and answer sequences in the semantics are hidden from the scheduler.

| Paper step | Lean interface |
| --- | --- |
| Section 2, source bounds, full prefixes and disjoint partition | [Source.beneath, Source.partition, Source.lifted, Source.cost](lean/Endpoint/Bridge.lean) |
| Section 3, lazy control and sequential composition | [body, fresh, policy, run_seq](lean/Endpoint/Plan.lean) |
| Section 4, prefixes and final work | [Cert, Cert.append, Cert.pay, Cert.batch](lean/Endpoint/Accounting.lean) |
| Section 4, probe, leaf, one winner, two timeouts | [enter, at_leaf, winner, fork](lean/Endpoint/Bounds.lean) |
| Lemma 2 for the actual recursive execution | [combine, reset, segments, blocks](lean/Endpoint/Induction.lean) |
| Section 5, halt flags, doubling, halving and round budgets | [scales, upgrade, rounds, race_rounds, realize](lean/Endpoint/Clock.lean) |
| Section 5, event count through every cut | [control](lean/Endpoint/Control.lean) |
| Section 5, output slots through termination | [clock_cut, slots](lean/Endpoint/Slots.lean) |
| Equation (4), Theorem 1 in the charged model | [scheduled, joint, acceptedUniform, accepted](lean/Endpoint/Main.lean) |

The script separately derives weaker claims and tries to use each as the original. A quadratic startup factor, a depth-dependent delay factor, and a restriction to nonempty inputs must each fail at the last assignment. The statement file remains fixed. These are interface tests, not counterexamples to the weakened theorems.

The externally supplied listing has the stated time, unique answers and exact child restrictions. The clocks assume nonnegative integer charges after normalization and a positive reporting unit. The proof includes prefix inequalities even just before a commit, the final payment, and the slot query for every index. The actual algorithm instantiates `policy` without reading the input's answer set. The scheduler uses the two execution outcomes and the timeout branch. It never emits a `pass` event. The extra instructions inherited from the first version cannot supply guesses about counts. Definitions of plans and lists describe executions mathematically. Constructibility of the root parameters, constant-factor machine simulation, memory representation, printing costs, asymptotic notation and the colored application are accounted for in the paper.

## Simulations

```sh
python3 -B checks/test.py
python3 -B checks/first.py
```

Compare standard output with [test.txt](checks/test.txt) and [first.txt](checks/first.txt), allowing platform line endings. Run without `-O`. The [scheduler](checks/schedule.py) uses round-zero and step polling, plus the split and leaf interfaces. Audit annotations expose return points to [test.py](checks/test.py). The observer can read the truth. The scheduler never consults the observer. The simulations count the payments in the model, not time spent inside Python.

* The small suite checks every answer set at depths 0 through 4. The 65,814 inputs include two at depth zero. There are also 75 tests with varied envelopes and 256 stress cases using the same masks and duration rules as the first version. The stress comparison uses $F=g=4$. On any given input all algorithms see the same clock, split cost and tie rule.
* The [baselines](checks/baseline.py) implement BFW Section 8.7 with $\beta=0$, both left-before-right and immediate internal credit, and the previous hierarchy with $p=2$ and $b=L=\lceil\sqrt{d+1}\rceil$. For first batches on full trees the two BFW orders coincide. The iterative loop checks both original implementations through depth 255. The growing-level diagnostic uses $p=\log_2(d+1)$ and $(L,b)=(2,1)$ only at the displayed depths.
* `deep` rows contain depth, cardinality, time of first nonempty batch (null if empty), peak net work, total work, work after the final nonempty batch, largest scale and number of double sibling timeouts. The two cases with depth 255 place clusters far apart. The tests called `late_peak`, `late_empty`, `source_inversion` and `source_tail` report the four work statistics in that order. The last two use explicit $(f,g,s)$ from the paper. Cases with $F=g$ are tests of the common envelope. Zero-time tests are about the abstract clock only.
* The checker rejects five damaged streams, including a missing half after two timeouts and an oversized terminal payment. It checks subtree answer sets, both parts of Lemma 2 at nested calls, the global slots and the event count. The implicit full-tree script stops at the first batch and makes no claim about full runs on those large inputs.

## Paper

Use Python 3.11+ with [the listed dependencies](paper/requirements.txt), Tectonic 0.17.0 and an available TeX bundle. Fetch the unmodified [official style](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) into `paper/jmlr2e.sty`, preserving LF endings. Its SHA-256 is `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`.

```sh
cd paper
SOURCE_DATE_EPOCH=1798815600 python3 -B build.py paper.tex --output rebuilt.pdf
python3 -B check_pdf.py rebuilt.pdf
```

Use `--cached` for an offline rebuild once the bundle is cached. Identical bytes can depend on the exact Tectonic build and TeX resources. Review [licensing and third-party exceptions](NOTICE.md) before redistribution.
