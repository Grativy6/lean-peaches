# The callback invoice · basket 60

[Inspect the ledger](index.html) · [Guide](README.md) · [Mathematics](ARGUMENT.md) · [Printable case](example.pdf)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward goal. This local study follows the two-height problem in basket 59. The formal source is pinned in both languages along with the earlier profile and labeling results.

## Proof inventory

[Shared terms](common/CallSheet.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/CallSheet.lean) · [Rocq](rocq/CallSheet.v) · [Verifier](verify.py) · [Log](results/Verification.txt)

| Names without Law | Scope |
| --- | --- |
| Down, Seeds, AllSeeds, Rise, Start, Stop | Inverse descent, all roots, strict period growth and a finite cutoff. |
| Entry, AllSlots, Index | Each eligible tied report occurs at a unique positive weight in a unique family. |
| Position, Bracket, Enumerate, Once, Everything, Roster, Cut | Counts, membership, no duplicate entries, exact coverage and both directions of the stopping rule. |
| Charge, Reduce, Triangle, Sum | Feasible office scales at each report and reduction to two possible fees. |
| Dense, DenseRange, Joint, JointBits | The exact invoice interval and necessary and sufficient fixed-width capacity. |
| Shapes, List, History, IndividualBits | The list contains every binary reply vector exactly once and needs one bit per line. |
| Statements, Coverage, Difference, FortyTwo | Match a vector to its bill. Every single flip matters. Count eight vectors for 42 at cap 512. |

62 matching bodies include 32 new theorem statements. The Lean check audited 32 new public results and 134 pinned results, with an inventory of 29 additional private helpers. Two Lean readers accepted one export. All 62 new Rocq declarations passed the assumption check and rocqchk checked dependencies. Both provers rejected 13 targeted changes. Matching statements still depend on reviewing the primitives of each language.

## Executable checks

- [Rust](receipt.rs) · [Independent checks](check.py) · [Results](results/Execution.txt). Two builds with overflow checks. Compared 2,689 invoices including every cap through 2,500, a second-order root recurrence and a discriminant scan through index 1,000,000. Enumerated all 3,126,250 ordered height pairs with 0 ≤ J < H ≤ 2,500. Tested both directions of line lookup, 16,511 explicit histories, 197,506 individual changes, and 3,803 attainable totals including multiplicities and reconstructed answers.
- [Case generator](crosscheck.py) · [Lean wrapper](proof/Reader.lean) · [Rocq wrapper](proof/Reader.v) · [Lean set](examples/Tables.lean) · [Rocq set](examples/Tables.v) · [Results](results/Agreement.txt). Fourteen invoice rulings, with concrete reply proofs for eleven possible totals. Eleven altered inputs to the proofs failed in each language. The example with total zero includes the empty reply vector.
- [Input binder](certify.py) · [Tests](check_receipt.py) · [Log](results/Bound.txt). Seven exact byte-bound requests and 91 negative controls. A local check regenerates both proof texts and the review file. Original inputs must come from the recipient’s own evidence. Digests alone cannot authenticate a branch.
- [Interface](results/Browser.txt). All seven bound CSVs, 15 example decisions, five widths, all 16,383 histories for zero through thirteen calls, 5,832 larger rank samples and 4,641 per-line disclosure checks. The executable checks of distributions are separate from the paired proofs. In particular, computed_ways is a program output except for the separately proved 512/42 count.

## Cases

| Cap and invoice | Paired receipt |
| --- | --- |
| [middle](./middle.csv) | [Lean](examples/middle/Tables.lean) · [Rocq](examples/middle/Tables.v) · [Report](examples/middle/review.json) |
| [wrong](./wrong.csv) | [Lean](examples/wrong/Tables.lean) · [Rocq](examples/wrong/Tables.v) · [Report](examples/wrong/review.json) |
| [zero](./zero.csv) | [Lean](examples/zero/Tables.lean) · [Rocq](examples/zero/Tables.v) · [Report](examples/zero/review.json) |
| [seventeen](./seventeen.csv) | [Lean](examples/seventeen/Tables.lean) · [Rocq](examples/seventeen/Tables.v) · [Report](examples/seventeen/review.json) |
| [floor](./floor.csv) | [Lean](examples/floor/Tables.lean) · [Rocq](examples/floor/Tables.v) · [Report](examples/floor/review.json) |
| [lost](./lost.csv) | [Lean](examples/lost/Tables.lean) · [Rocq](examples/lost/Tables.v) · [Report](examples/lost/review.json) |
| [second](./second.csv) | [Lean](examples/second/Tables.lean) · [Rocq](examples/second/Tables.v) · [Report](examples/second/review.json) |

## Replay

Use the extracted folder. The browser is standalone. Full replay used Python 3.12.3 with its standard library, Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
python3 -B certify.py middle.csv --compare examples/middle
~~~

Build with `rustc --edition=2021 -Dwarnings -C overflow-checks=true -O receipt.rs`. Use one request per line on standard input. The first number in every line is the inclusive height cap.

~~~text
invoice 512
row 512 4
find 512 288 280
charge 512 1100001
ways 512 42
witness 512 42
invoice 18446744073709551615
~~~

- Invoice gives the line count, minimum, maximum, total bit count, first excluded root pair and semicolon-separated triples of square index, triangular index and line count.
- Row numbers start at one. Find reverses the lookup. A row reports its index, both heights, then both possible charges.
- Charge accepts a binary reply string in ledger order. Use a dash for zero lines. Ways counts compatible histories.
- Witness returns one pair per group. The first number selects that many lines from the front to double. The second is the additional weight to double, or zero if none. For 42 the pair 2,1 selects 7, 6 and 1. This says one such explanation exists.

For every unsigned 64-bit cap the first excluded group, invoice, lookup and compact witness fit in unsigned 128-bit arithmetic. Periods start at 72 and grow by a factor greater than nine. For a positive cap B this implies K < B/64 and W ≤ K(K+1)/2 < 2^115. The first excluded root is below 2^35. Even the high intermediate product in the witness fits. Explicit replies are limited to 1,024 lines. Counting compatible histories is limited to 120 lines, since the count can approach 2^K. An out-of-range total can be rejected before counting.

Individual CSV proofs and the viewer accept caps through 2,500 and totals through 1,300. The viewer uses at most 35 replies, so its integer counts stay below 2^53. Formats, compiled executables, the truth of the input and actual business arrangements remain outside the mathematical guarantee.

## Unresolved

[What if two branches compare their replies?](NEXT.md) The eight-history example is verified. The exact limits on what larger coalitions can distinguish are still being investigated.
