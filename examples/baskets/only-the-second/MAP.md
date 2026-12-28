# The second envelope · basket 58

[Interactive](index.html) · [Printed case](example.pdf) · [Purpose](README.md) · [Proof](ARGUMENT.md)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward goal. This local example continues the private Chain Theorem question from Chris and Chat Hearthline, through baskets 56 and 57. The earlier frequency equations and decoder are pinned with the proof.

## Common proof

[Terms](common/SecondPeak.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/SecondPeak.lean) · [Rocq](rocq/SecondPeak.v) · [Verification](verify.py) · [Log](results/Verification.txt)

| Names without Law | What to inspect |
| --- | --- |
| Value, Unit, Block, Short | Exact positions and multiplicities of the two largest values. The only possible contribution of a shorter strip at the second height. |
| Peak, Flat, Profile | Assemble an arbitrary nonempty collection of odd-chain factors and handle the single-height exception. |
| Bit, Window, Need | Two heights and a bit suffice for the scale. A 53-drawer pair defeats every rule on heights alone. |
| Divisor, Grid, Second, Cross, Expose | The gcd method and agreement with the other envelope on valid packets. |
| Peeling, Necessity, Completion, Choices | Identify every odd chain, construct a compatible office and characterize all of them. |
| Decision, No | Exact acceptance and rejection from B alone. |
| Product, Floor, Budget, Three | Sharp total, equality criterion, stock guarantee and the 15/17/23 example. |
| Map, Amplify, Multiply, Detached | Positive uniform rescaling gives another valid B. Every multiplier above one breaks compatibility with the old A. |

The 59 matched bodies include 29 law statements. Lean checked 35 private helpers plus 29 public theorems and 77 pinned results. Two Lean readers accepted one export. All 65 new Rocq declarations passed the assumption audit and rocqchk ran with dependencies. Thirteen mutations failed inside a proof in each language. Matching text and declared types still require review of the primitives. The two proof assistants share this specification.

## Executable evidence

- [Rust stock reader](stock.rs) · [Test and independent recurrence](check.py) · [Raw card generator](recover.py) · [Results](results/Execution.txt). Two optimization levels with overflow checks. A recurrence tracked cost, last marked position and per-drawer appearances for all 33,727 eligible multisets through 45 drawers. They gave 16,337 different B envelopes. Through 23 drawers the test also counted 75,199 explicit cards in 260 stacks. It compared every bag of up to ten slips marked 1 through 8, including the empty one. Of 43,758 such inputs 18 were valid. It tested 898 completions for scales through 200 and four large boundary cases.
- [Case generator](crosscheck.py) · [Reader in Lean](proof/Reader.lean) and [Rocq](proof/Reader.v) · [All Lean claims](examples/Tables.lean) · [All Rocq claims](examples/Tables.v) · [Check](results/Agreement.txt). Thirteen positive claims bind the measurements, count list, scale, supplied stock, upper limit, and exact stock decision to the theorems. Six negative claims rule out a compatible origin. Eleven altered claims failed per language.
- [Input replay](certify.py) · [Binding tests](check_receipt.py) · [Verification](results/Bound.txt). Eight saved requests, 98 refusals. The comparison uses freshly regenerated proof texts. Diagnostic codes on bad mail and the CSV parser are tested software.
- [Browser checks](results/Browser.txt). Five widths, all 19 sample decisions, eight exported CSV comparisons, the small-box totals and the 665 possible completions across scales through 160. The page enumerates possible lengths for inspection. That enumeration is outside the formal proof.

## Bound inputs

| Submitted stock and counts | Pair and report |
| --- | --- |
| [seventeen](./seventeen.csv) | [Lean](examples/seventeen/Tables.lean) · [Rocq](examples/seventeen/Tables.v) · [Receipt](examples/seventeen/review.json) |
| [enough](./enough.csv) | [Lean](examples/enough/Tables.lean) · [Rocq](examples/enough/Tables.v) · [Receipt](examples/enough/review.json) |
| [copper](./copper.csv) | [Lean](examples/copper/Tables.lean) · [Rocq](examples/copper/Tables.v) · [Receipt](examples/copper/review.json) |
| [olive](./olive.csv) | [Lean](examples/olive/Tables.lean) · [Rocq](examples/olive/Tables.v) · [Receipt](examples/olive/review.json) |
| [river](./river.csv) | [Lean](examples/river/Tables.lean) · [Rocq](examples/river/Tables.v) · [Receipt](examples/river/review.json) |
| [hill](./hill.csv) | [Lean](examples/hill/Tables.lean) · [Rocq](examples/hill/Tables.v) · [Receipt](examples/hill/review.json) |
| [overlap](./overlap.csv) | [Lean](examples/overlap/Tables.lean) · [Rocq](examples/overlap/Tables.v) · [Receipt](examples/overlap/review.json) |
| [missing](./missing.csv) | [Lean](examples/missing/Tables.lean) · [Rocq](examples/missing/Tables.v) · [Receipt](examples/missing/review.json) |

## Replay

Python 3.12.3 with its standard library, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with standard library and rocqchk, and rustc 1.99.1. Run from the complete extracted folder.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
python3 -B certify.py river.csv --compare examples/river
python3 -B landmark.py
~~~

Build with `rustc --edition=2021 -Dwarnings -C overflow-checks=true -O stock.rs`. The reader takes one ASCII line per request, with one space between fields. A dash denotes empty mail.

~~~text
quote 17 16,16,16,16,16,16
make 8 3,3,3
quote 23 16,16,16,16,16,16
~~~

The make command takes a scale and odd-chain **lengths**. A fit reply gives H, J, their two frequencies, gcd, scale, sharp stock bound, enough or short, and the odd lengths. Input bounds are 191 slips, positive counts up to 2^108 and nonnegative stock fitting an unsigned 128-bit integer. On that domain the intermediate scale is at most 2^108. A tested factor is at most 191 before products are formed, so intermediate strip values stay below 2^124. A diagnostic for syntax or range certifies nothing about feasibility.

The browser and individual proof generator use at most 30 slips, counts up to 320, and stock through 512. A compatible envelope then has M≤160. The page is wholly offline. Its arithmetic is separate from proof replay.

## Unresolved

[When does one bit matter?](NEXT.md) · [Bounded census and recurrence](landmark.py) · [Output](results/Landmark.txt). The larger family, 51-drawer minimality and one-slip correction are further questions. The complete card-to-frequency derivation remains a hand argument with finite support.
