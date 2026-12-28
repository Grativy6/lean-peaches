# The price of one bit · basket 59

[Take the call](index.html) · [Guide](README.md) · [Proof](ARGUMENT.md) · [Printed example](example.pdf)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward goal. Local continuation of the post-office workshop. Basket 57 introduced the two profiles and basket 58 the two heights. Those sources are pinned in this kit.

## Matched laws

[Terms](common/OneMoreBit.terms) · [Headers](common/Vocabulary.txt) · [Lean](lean/OneMoreBit.lean) · [Rocq](rocq/OneMoreBit.v) · [Verifier](verify.py) · [Log](results/Verification.txt)

| Names without Law | What they prove |
| --- | --- |
| Observer, Reverse, Realize, ScaleMenu | All and only the feasible heights and scales, including the constant case. |
| Bridge, Tie, Fundamental, Separate | Two different scales mean an even gap at a nontrivial square-triangular ratio. Conversely every such case is a tie. The bit distinguishes both origins. |
| Slip, WeightBound, SmallEven | Number of slips, cost of a repeated factor, and the short even-chain alternatives. |
| Shared, Full | The two general lower bounds at fixed overlap indices. |
| Smallest, FullMinimum, SmallHit, FiftyOne | The absolute minimum sizes 37 and 51 and actual examples. |
| Construct, Sharp, SmallReach, LargeReach | Both bounds attained for every overlap, with the stated two indices. |
| Renew, Larger | Larger indices and unbounded common office sizes. |
| NoCap | Arbitrarily large offices at each feasible choice of H, J and M. |
| Locate, Report, Ask, Direction | Integer root brackets certify the entire menu, the need for a call and the meaning of its answer. |

Both languages declare 65 shared bodies including 28 laws. The Lean audit checked 106 pinned public results, 28 new public results and an inventory of 30 new private helpers. Two Lean readers accepted the same export. All 57 new Rocq declarations passed the assumption audit and rocqchk checked dependencies. Twelve altered versions failed inside proofs per language. Inspect primitive meanings as well as matching text. The paired statements use the profile equations. The step to the actual lamps is a hand argument with finite tests.

## Software and cases

- [Rust](reader.rs) · [Independent reference](check.py) · [Raw cards](recover.py) · [Results](results/Execution.txt). Two builds. Compared 263,169 reports in the small square and direct card recurrences for 97,283 eligible manuals through 51 drawers. Of these, 260 manuals also had explicit full-card enumeration. Checked 48 actual length lists in twelve larger constructions, 763 wide comparisons, and 30 negative controls with a stream framing test.
- [Bridge](crosscheck.py) · [Lean wrapper](proof/Reader.lean) · [Rocq wrapper](proof/Reader.v) · [All Lean cases](examples/Tables.lean) · [All Rocq cases](examples/Tables.v) · [Log](results/Agreement.txt). Fifteen compiled reports. Three require the bit, six are determined and six impossible. Ten altered claims rejected per language.
- [File replay](certify.py) · [Binding tests](check_receipt.py) · [Log](results/Bound.txt). Six exact file comparisons, 82 negative controls. The reader constructs both proof texts afresh and does not execute a proof file supplied by the sender.
- [Browser trials](results/Browser.txt). Compared all fifteen reports at five widths, six original downloads, both answers, the two constructions, high precision controls and totals over the small square. The browser uses integer arithmetic. Large diagrams are schematic. The browser and source parsers are outside the proof kernel.

## File examples

| Two measurements | Exact candidates |
| --- | --- |
| [river](./river.csv) | [Lean](examples/river/Tables.lean) · [Rocq](examples/river/Tables.v) · [Report](examples/river/review.json) |
| [copper](./copper.csv) | [Lean](examples/copper/Tables.lean) · [Rocq](examples/copper/Tables.v) · [Report](examples/copper/review.json) |
| [next](./next.csv) | [Lean](examples/next/Tables.lean) · [Rocq](examples/next/Tables.v) · [Report](examples/next/review.json) |
| [odd](./odd.csv) | [Lean](examples/odd/Tables.lean) · [Rocq](examples/odd/Tables.v) · [Report](examples/odd/review.json) |
| [one-height](./one-height.csv) | [Lean](examples/one-height/Tables.lean) · [Rocq](examples/one-height/Tables.v) · [Report](examples/one-height/review.json) |
| [wrong](./wrong.csv) | [Lean](examples/wrong/Tables.lean) · [Rocq](examples/wrong/Tables.v) · [Report](examples/wrong/review.json) |

## Replay

Open the HTML file directly. The proof suite used Python 3.12.3 without external packages, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
python3 -B certify.py river.csv --compare examples/river
python3 -B callbacks.py
~~~

Build the text reader with `rustc --edition=2021 -Dwarnings -C overflow-checks=true -O reader.rs`. Give one request per line on standard input.

~~~text
read 288 280
answer 288 280 yes
answer 288 280 no
read 36 35
read 73 70
make 6 8
make 35 49
~~~

The reply to read lists the decision (none, one, ask), gap, lower square and triangular indices, then full-gap and half-gap candidates. Zero disables a slot. When the gap is odd the triangular bracket is unused. When H≤J both indices are unused. Only an ask report accepts a yes or no. The make command takes c and d, checks the overlap equation and returns both sharp costs and four physical chain lists.

Inputs are unpadded decimal integers separated by single spaces. Read and answer accept unsigned 64-bit heights. Make accepts unsigned 32-bit indices. Intermediate root searches use unsigned 128-bit arithmetic. The last lower-index product is bounded by the integer target times its scale. Checking the next index in the proof uses unbounded natural numbers.

Small CSV proof mode supports heights through 2,500. The wider HTML and Rust readers cannot claim a new checked receipt just because the same algorithm works on smaller examples. An out-of-format refusal differs from proving no possible office.

## Unresolved

[Aggregate call counts](NEXT.md) · [Program](callbacks.py) · [Results](results/Callbacks.txt). Counting distinct reports, exhausting all possible overlaps, and recovering a damaged slip are separate from the paired statements in this edition.
