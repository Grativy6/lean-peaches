# One manual or two? · basket 56

[Compare sites](index.html) · [Start here](README.md) · [Hand argument](ARGUMENT.md) · [Print](example.pdf)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward workshop. Study based on Chris Pang and Chat Hearthline’s Chain Theorem. Read the [initial argument](RETURN.md) alongside the formal version. This page records the subsequent proof checks. The portable edition calls the counting script `manual_counts.py` to avoid a name collision with Python’s standard library. The script and all proof sources are byte-identical to the first kit. The five example receipts were regenerated for the new import and filename.

## The paired counts

[Shared terms](common/TwoPencils.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/TwoPencils.lean) · [Rocq](rocq/TwoPencils.v) · [Verifier](verify.py) · [Results](results/Verification.txt)

| Names without the final Law | What the proofs cover |
| --- | --- |
| Word, Distinct, Divider | Enumerate every composition of a given mass once. |
| List, Once, Parity, Split | Eligible ordered or sorted rows, no duplicates, odd parity and the split by odd-chain count. |
| Unit, Path | Remove singletons from the partition count and count ordered candidates by Fibonacci recurrence. |
| OddStep, Marked | Count ordered rows with just one odd chain from the three possible first-part cases. |
| Insert, Remove, OddSum | Remove the unique odd part from a sorted rejection and reverse the construction, including the empty partition. |
| Family, Order, Tag | The two closed counts and fixed-width capacity of an exact manual label. |
| Canonical, Rigid, Quotient, Return | Sorted representatives classify winning lists precisely by their multiplicities. |
| Coin, Table, Cell, Read | Verify finite partition tables and derive the sorted count from checked entries. |

The common files include 46 matching bodies, of which 25 are theorems’ statements. The Lean replay includes 52 pinned results. Both Lean readers accepted one shared export. The new Rocq source has 63 proved declarations including helper lemmas, all closed under the global context. Each language rejected ten targeted changes.

The mathematical starting point is the chain rule on lists, with minimum part two and at least three odd parts. Reduction of arbitrary lamp systems to chains and reconstruction of the chain multiset from an unlabeled card stack are separate hand arguments with bounded checks. A manual number is a position within an agreed ordering convention. The paired classification covers the sorted lists, and does not certify a claim about a physical installation.

## Receipts and implementation

- [Rust](drawers.rs) · [Reference checks](check.py) · [Execution results](results/Execution.txt). Two builds matched the formulas through allowance 90 and returned identical partition grids through allowance 10. Rank and inverse queries covered 3,064 types through allowance 16. The checker compared 17,392 site orders with their canonical representatives and tested 9,698 different manual pairs through allowance 11. Direct transfer checks covered 49,801 legal cards across 572 stacks through allowance 8.
- [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v) · [Generator](crosscheck.py) · [Concrete Lean](examples/Tables.lean) · [Concrete Rocq](examples/Tables.v) · [Results](results/Agreement.txt). Nine requests, 48 audited declarations and nine rejected changes per language. Matching files carry an address bijection, checked on every potential legal card by a general transport proof. Different lists carry a discrepancy in length multiplicities. A row with one odd chain is rejected before comparison.
- [Original file binding](certify.py) · [Tests](check_receipt.py) · [Log](results/bound.txt). Five separate inputs, 57 refusals. The bytes, request order, code digests and generated proof files are checked. The index order, smallest-card histograms, drawing and input parser are tested computations.
- [Browser checks](results/Browser.txt) include all five sample downloads, both directions of the visible map, 912 pair selections, 5,825 physical orders and 146 types through 21 drawers, and five offline widths.

## Earlier desk work and next experiment

- [Lamp census](census.py) · [Results](results/census.txt). Exact small-case enumeration of interval banks and all admitted cards. The counts of antichains include the empty bank, giving one more per size than the board’s nonempty search.
- [Card recovery](recover.py) · [Results](results/shapes.txt). A check of 260 winning types and their renamed copies through 23 drawers.
- [Counting pilot](manual_counts.py) · [Results](results/numbers.txt). Closed formulas compared to independent recurrences through allowance 150. The CPU tests use exact integers.
- [Two frequency tables](FREQUENCIES.md). [Original version](histograms.py) and [first check](results/histograms.txt) use the supplied number of smallest cards. The [follow-up](two_counts.py) and [second check](results/unlabeled.txt) derive it. These are exploratory computations and a hand argument.

## Replay

Open index.html locally. For the full verification use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 including its standard library and rocqchk, and rustc 1.99.1. No external Python libraries or Rust crates are needed. Keep Python assertions enabled for the earlier experiments.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
python3 -B census.py
python3 -B recover.py
python3 -B manual_counts.py
python3 -B histograms.py
python3 -B two_counts.py
~~~

[Replay individual files](README.md#carry-a-branch-comparison). The paired proof path takes allowances 4 through 10 and all chain lengths at least two. Each list sums to 2k+1. Decimal inputs are unpadded.

Build the standalone reader with `rustc --edition=2021 -C overflow-checks=true -O drawers.rs`. Send one request per line. Use allowances 4 through 90 for counts, manual numbers and comparisons. The table command is limited to allowance 10. Labels begin at zero. Displayed drawer destinations begin at one.

~~~text
count 8
site 5 3,3,3,2
manual 10 62
compare 5 3,3,3,2 2,3,3,3
compare 10 3,9,9 5,5,11
table 5
~~~

The count response gives ordered layouts, sorted manuals and the least number of identifying bits. A match gives a manual number and the destination of every drawer. A mismatch gives two indices, the first length whose multiplicities differ and the two multiplicities. One odd chain, an out-of-range index and malformed input have separate responses.

## Unresolved

Can a branch recover its manual from two anonymous frequency tables, even when nobody sends the number of drawers, the allowance or a single card?
