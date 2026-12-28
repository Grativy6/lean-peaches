# Two at the till · basket 61

[Open the viewer](index.html) · [Purpose](README.md) · [Proof](ARGUMENT.md) · [Printable example](example.pdf)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward workshop. A local continuation of The callback invoice. The one-group price list and the public total of 42 come from that study. The general result here applies to consecutive rates with no repetitions.

## Paired results

[Shared bodies](common/TwoAtTheTill.terms) · [Primitive definitions](common/Vocabulary.txt) · [Lean](lean/TwoAtTheTill.lean) · [Rocq](rocq/TwoAtTheTill.v) · [Verifier](verify.py) · [Log](results/Verification.txt)

| Names without Law | What to inspect |
| --- | --- |
| Cell, Skip, Free, Excess, Ordinary | The Boolean test for residual sums, with the named positions removed. |
| Sweep, SoloRoom, DuoRoom | Five single deletions and 49 double deletions as starting cases. Induction handles the rest. |
| Replies | Equivalence between successful residuals and existence of full reply histories with the requested marks. |
| TestOne, TestTwo, Four, OneLine, AnyPair, Break, Buyer | Both directions of the exact public criteria, four-line exception, seven-line lower bound and tests on the actual bill. |
| AtSeven, FirstPair, Scope | The connection to the original bill at cap 512 and the result for every named pair. |
| FullExposure, BothKnown, FourPrices | One full surviving seven-bit sequence and exact counts in all four cells at weights six and seven. |

The shared section has 49 matching bodies including 22 laws. Lean checked 22 new public declarations and 166 pinned results, with an inventory of 24 new private helpers. Both Lean readers accepted the same export. All 46 new Rocq declarations passed the assumption audit, and rocqchk replayed dependencies. Twelve targeted edits failed inside proofs in each language. Inspect the primitive definitions in both languages alongside the common text.

## Software and data

- [Rust](till.rs) · [Exhaustive and large checks](check.py) · [Results](results/Execution.txt). Two builds. All 16,380 histories through 13 lines starting at two. Checked 22,477 pair tables and 27,132 ranked paths. Also checked 320 boundary queries, 32 large tables, 150 large witnesses and 27 invalid requests.
- [Generator](crosscheck.py) · [Lean helper](proof/Reader.lean) · [Rocq helper](proof/Reader.v) · [All Lean cases](examples/Tables.lean) · [All Rocq cases](examples/Tables.v) · [Log](results/Agreement.txt). Twelve overall verdicts and 48 complete cells. Each cell has a duplicate-free list, an equivalence with the required observed answers and total, a count, and an equality to a recomputed display mask. Eleven altered claims failed per prover.
- [Individual checks](certify.py) · [Binding tests](check_receipt.py) · [Results](results/Bound.txt). Six exact byte-specific receipts, 88 rejections. The verifier regenerates the report and both proof files from an independently supplied CSV. It does not execute a received proof file.
- [Browser checks](results/Browser.txt). Twelve examples at five widths, all four boxes per example, six byte comparisons, and 2,394 bill-pair probes across all small schedules with 11,260 compatible paths. The page enumerates local examples. It does not run a proof assistant.

## Saved cases

| Original request | All four cells |
| --- | --- |
| [two-yes](./two-yes.csv) | [Lean](examples/two-yes/Tables.lean) · [Rocq](examples/two-yes/Tables.v) · [Review](examples/two-yes/review.json) |
| [balanced](./balanced.csv) | [Lean](examples/balanced/Tables.lean) · [Rocq](examples/balanced/Tables.v) · [Review](examples/balanced/review.json) |
| [one-away](./one-away.csv) | [Lean](examples/one-away/Tables.lean) · [Rocq](examples/one-away/Tables.v) · [Review](examples/one-away/review.json) |
| [exception](./exception.csv) | [Lean](examples/exception/Tables.lean) · [Rocq](examples/exception/Tables.v) · [Review](examples/exception/review.json) |
| [large](./large.csv) | [Lean](examples/large/Tables.lean) · [Rocq](examples/large/Tables.v) · [Review](examples/large/review.json) |
| [wrong](./wrong.csv) | [Lean](examples/wrong/Tables.lean) · [Rocq](examples/wrong/Tables.v) · [Review](examples/wrong/review.json) |

## Replay

Python 3.12.3 with its standard library, Lean 4.37.0-rc1 and leanexport, leanchecker and lean4lean, Rocq 9.3.1 including the standard library and rocqchk, and rustc 1.99.1 were used. From the extracted kit run

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
python3 -B certify.py balanced.csv --compare examples/balanced
python3 -B faces.py
~~~

Build with `rustc --edition=2021 -Dwarnings -C overflow-checks=true -O till.rs`. Send one request per line.

~~~text
test 7 42
pair 7 42 6 7
pick 7 42 6 7 0 0
pair 7 42 1 2
test 4 14
~~~

- Test takes line count and total. The two flags mean every single answer is possible and every pair has all four patterns. An invalid bill returns none.
- Pair adds two increasing base rates a and b. The four cells select (p,q) = (0,0), (1,0), (0,1), (1,1), where p is the reply on a and q the reply on b. This matches the page read across the top row and then across the bottom. A cell gives its count followed by its marks in descending weight order. Zero is yes, one is no, a question mark means both occur. An empty group gets a dash. The formal mask uses 2 for an unresolved position and the empty list for no history.
- Pick adds the cell and the zero-based rank within its lexicographically ordered paths. Impossible choices return no-path. The selected path is a compatible example only.

The universal test accepts k from 2 through the unsigned 64-bit maximum. Prices use unsigned 128-bit integers. Even the top charge k(k+1) fits. The table and path readers accept up to 120 lines, with at most 2^118 histories in a cell. Browser and CSV proof modes accept 2 through 8 lines and submitted totals through 99. Rejection for malformed or out-of-range input carries no mathematical verdict. Source interpretation, authenticity and the software implementation are separate from the paired theorems.

## Unresolved

[Five faces at 42](NEXT.md) · [Pilot](faces.py) · [Output](results/Faces.txt). Group geometry, optimal larger disclosure rules and inference under other side information remain separate questions.
