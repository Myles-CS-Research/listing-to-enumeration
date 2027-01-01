# Reproducing the claims

Use a clean copy of the release tree. Commands below start at its root. Python scripts for the proof and simulations need only Python 3.10 or later and the standard library. Use Python without optimization. The optional manuscript checks have separate requirements.

## Lean 4

Install the official Lean 4.33.1 distribution with its matching `leanchecker`. If using elan, make that toolchain available first. No mathlib, Lake build or downloaded proof cache is required.

~~~sh
python3 -Bu lean/verify.py
~~~

The driver compiles all 15 project modules from source in dependency order, with a fresh temporary object directory and a private `LEAN_PATH`. It checks the hashes of the three statement files, compiler diagnostics and the axiom reports. It runs two negative compilation tests and invokes `leanchecker -v Listing`, requiring every project module in the replay report. This uses the checker shipped with Lean, not an independent kernel implementation. The option `--skip-replay` is only a shorter diagnostic.

[Main](lean/Listing/Main.lean) checks four theorems against types written separately from the scheduler. Read these types before the proofs.

| Theorem in namespace Listing | Target | Content |
| --- | --- | --- |
| accepted | [Claim](lean/Listing/Challenge.lean) | One policy per fixed integer level count $p>0$ and admissible size parameters, for abstract answers and handles |
| acceptedBits | [BitClaim](lean/Listing/BitModel.lean) | Original suffix split, lifting to root strings, split costs, and the rounded constant-delay choice |
| acceptedTrade | [TradeClaim](lean/Listing/TradeModel.lean) | All $q,b>0$, $L=qb$, $d<L^p$, with startup $C_p bL^p F$ and gap $C_p qg$ |
| acceptedLinear | [LinearClaim](lean/Listing/TradeModel.lean) | $b=1$, $q=L$, with $L^p\le 2^p(d+1)$ |

The witness uses $C_p=3\cdot48^p$. For $q=1$ the statement proves $(L L^p)^p\le(2^p(d+1))^{p+1}$ using integers. Taking the positive real root and fixing $p\ge 1/\varepsilon$ are elementary paper steps. Asymptotic constants also account for machine operations.

[Challenge](lean/Listing/Challenge.lean) defines the instruction language and `Meets`. The latter excludes any escaping pass, requires a permutation of the full list and no duplicates, and bounds the charged work through **every** event cut. At zero-based slot $i$ it equates the optional answer at that index in the ready queue history to the optional answer in the complete sequence. The first missing item is the termination signal. Total work is bounded even after the last commitment. This includes depth zero, empty output, zero-length events and ties. A negative test supplies coverage without timing. The other restricts the result to positive depth. Both must fail at the final type check for the original claim.

### Proof map

| Paper step | Lean files and principal results |
| --- | --- |
| Definition 28 and the common cost envelope | [BitModel](lean/Listing/BitModel.lean), [Bridge](lean/Listing/Bridge.lean) with Source.partition, Source.lifted and Source.cost |
| Lazy program equations and disjoint coverage | [Streams](lean/Listing/Streams.lean) with run_collect and run_plug, [Correct](lean/Listing/Correct.lean) with content_mix, Covers.mix_ok and Covers.sub_ok |
| Score, collector and initial level | [Scores](lean/Listing/Scores.lean), [Accounting](lean/Listing/Accounting.lean) with hit, miss and mix_bound, [Scale](lean/Listing/Scale.lean) with rounds and start |
| Peak inside a replacement and all levels | [Last](lean/Listing/Last.lean) with cert and last_pass, [Grid](lean/Listing/Grid.lean) with grid_bounds and grid_boost, [Hierarchy](lean/Listing/Hierarchy.lean) with schedule and hierarchy |
| Every cut, clock and endpoint choices | [Slots](lean/Listing/Slots.lean) with clock_cut and slots, [Bridge](lean/Listing/Bridge.lean) with rootBound and radixPower, [Endpoints](lean/Listing/Endpoints.lean) with finishGrid and timed |

All four acceptance theorems use only `propext`, `Classical.choice` and `Quot.sound`. The verifier checks those and seven intermediate reports against the same allowlist. The specification hashes detect later edits, not errors in modeling.

### What enters from outside Lean

The source supplies an abstract deterministic completion time and a duplicate-free answer list for each subproblem. It supplies the suffix identity, local listing and split inequalities, monotone bounds and $g>0$. The policy has no instruction for reading these lists, times or cardinalities ahead of completion. Its branch instructions implement leaf inspection, splitting and racing. The proof constructs the same policy before the source is chosen. The duration comparison in the interpreter describes the outcome of alternating steps.

The paper connects this semantics to the operational conventions of [Bringmann, Fischer and Wang, Sections 8.1–8.8](https://arxiv.org/abs/2606.02183v2). This includes computing the bounds, absorbing constants, maintaining word counters, lazy execution without constructing a decision tree, scratch memory, prefix representation, batch splicing and reporting each full answer in $O(g)$. Lean does not verify a RAM implementation, the Python interpreter, asymptotic notation or the colored hypergraph application. Explicit bit I/O costing more than the stipulated report unit would require a separate bound.

## Finite tests and comparisons

~~~sh
python3 -B checks/simulate.py > observed.json
diff -u checks/expected.json observed.json
python3 -B checks/first.py > observed-first.txt
diff -u checks/first.txt observed-first.txt
python3 -B checks/order.py > observed-order.txt
diff -u checks/order.txt observed-order.txt
~~~

The reference interpreter advances hidden deterministic jobs one step at a time. Observer counters and the raw answer mask are for testing only. With $p=2$, it checks both endpoints on 65,814 subsets including depth zero. It also tests 60 cases with different cost ratios, a concrete larger-winner example and three rejected streams. The stress set uses seed 20270101, 32 masks per depth at depths 6, 8, 10 and 12, and two timing rules. These are 256 cases. Each has both endpoints for $p=1,2,3,4$ and one interior choice $(p,q,b)=(2,2,2)$. Counts in `events` describe a single pass through those nine schedules. A separate run verifies each proven slope.

The sibling baseline implements the $\beta=0$ choice of BFW Section 8.7 with the same root envelope, job clocks, split cost, tie rule and step accounting. It gets no extra hierarchy charges. The diagnostic `max_excess_at_slope_4` uses a common slope of four for all schedules. It credits completed batches immediately, including a right winner. The second program stops at the first nonempty internal batch on a full implicit tree. It never materializes the entire tree. The third program also tests the left-before-right order in the original pseudocode, which delays the credit for a winning right batch until the left call returns. Immediate credit helps the sibling baseline on 175 of the 256 stress cases at slope four. Both orders give the same four worst-case values on this sample and the same first-batch values on the full trees. These are model costs. They measure neither Python runtime nor the externally scheduled delay.

## Rebuilding the paper

Use Tectonic 0.17.0 and Python 3.11 or later. The build checks the official style against SHA-256 `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. In a working copy with the PDF check dependencies installed, run the following.

~~~sh
cd paper
python3 -m pip install -r requirements.txt
curl -fL https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty -o jmlr2e.sty
SOURCE_DATE_EPOCH=1798800000 python3 -B build.py paper.tex --output rebuilt.pdf
python3 -B check_pdf.py rebuilt.pdf
~~~

Use `--cached` on the build command only with a populated TeX cache. The epoch fixes PDF timestamps. Engine, TeX bundle and font changes can affect bytes. Read the diagnostic log and inspect the rendered pages. The published build has underfull box notices including lines at the ends of proofs in the official style. No overflow, missing references or missing glyphs were accepted.

## Integrity

From the unmodified tree run `sha256sum -c SHA256SUMS`. This file covers every distributed file except itself. The separate release checksums cover the packaged ZIP, standalone paper and this manifest.
