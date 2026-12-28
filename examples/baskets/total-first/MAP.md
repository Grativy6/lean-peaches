# Read the total first · basket 54

[Start](README.md) · [Exercise](index.html) · [Hand argument](ARGUMENT.md)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward workshop. Study of two-stage readings. The five group sizes in the main example come from the previous two anonymous-review studies.

## Exact statements

[Paired terms](common/TotalFirst.terms) · [Primitive vocabulary](common/Vocabulary.txt) · [Lean](lean/TotalFirst.lean) · [Rocq](rocq/TotalFirst.v) · [Verifier](verify.py) · [Results](results/Verification.txt)

| Names with Law omitted | Scope |
| --- | --- |
| Bits, Head | Minimum bit count and prefix test as a half-open interval. |
| Volume, Place | Lower bound for arbitrary disjoint blocks and aligned construction, largest first. |
| Block, Necessary, Construction, Exact | Equivalent block description and necessary and sufficient price for each deadline request. |
| Word, Stop, Same, Read | Full word fits, its prefix names one group, every page gives that group the same first answer and distinct pages remain recoverable. |
| Later, Longer, Minimum | Relaxing deadlines and adding bits preserve feasibility. A working positive length is minimal exactly when the preceding length costs too much. |
| Late, Slack, OneMore | Without binding deadlines the rounded price can cost at most one extra bit. |
| Double, StopSearch, Never, Early | Finite stopping rule and eventual feasibility even for arbitrary individual deadlines. |

The new cores share 43 definition bodies including 22 law statements. The Lean export includes 52 pinned results. Both Lean readers checked the same export. All 43 new Rocq declarations including helpers passed the assumption check and dependency replay. Eight deliberate alterations failed on each side. Matching source terms and pinned vocabulary still require interpretation by a reader. These proofs are separate implementations of a common specification.

## The 23-case bridge

[Three statements](link/Handoff54.terms) · [Lean](link/Handoff54.lean) · [Rocq](link/Handoff54.v) · [Replay](bridge.py) · [Results](results/Bridge.txt)

The script pins [TwoMore](link/TwoMore.terms) and [LedgerNumber](link/LedgerNumber.terms) from baskets 52 and 53. It checks the two earlier CSV files, rebuilds the new [desk input](desk.csv) into a temporary Ticket module and imports the three studies together. The original rows admit the displayed ledger, the full and filtered pages represent the same trades, and the new packet delivers the result at the stated depth. Four edits per prover changed the original page, local page, word or first stop. All failed. These three concrete statements are counted separately from the general laws.

## Execution and individual proof receipts

- [Rust](stop.rs) orders blocks, reads possible completions of a partial input, and searches for the minimum width. [Python](check.py) computes each address as a sum and separately searches binary partitions. [Execution log](results/Execution.txt). In 33,984 small settings, 3,666 fit at the chosen width, 5,070 required a longer width, and 25,248 could never fit. Two builds also checked complete and partial words on the stated smaller range, boundary examples and 22 malformed controls.
- [Browser checks](results/Browser.txt) cover five offline widths. All ten pages of the six-overlap group produced identical paused buyer text. The browser also checked the 33,984 small layouts and 75,354 full strings on the fitting ones. The HTML is a local two-sided demonstration.
- [Concrete generator](crosscheck.py) · [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v) · [Tables in Lean](examples/Tables.lean) · [Tables in Rocq](examples/Tables.v) · [Log](results/Agreement.txt). Fifteen requests, 91 audited declarations and 12 rejected changes per language. The readers check the group layout or refusal, exact minimum or permanent shortfall, and selected message where applicable. The decode helper relates accepted words to the assigned group and local page.
- [Receipt writer](certify.py) · [Binding tests](check_receipt.py) · [Results](results/Receipt.txt). Four original inputs replayed and 54 changes or invalid inputs were rejected. Source bytes, numeric claims, implementation digests and generated proof texts are compared. A fresh proof starts at the numerical data. Program behavior is tested on the reported inputs.

## Replay

Open index.html directly. For complete replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with standard library and rocqchk, and rustc 1.99.1. No additional Python packages or Rust crates are needed.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
python3 -B bridge.py
~~~

[Compare the original files](README.md#carry-the-request). The individual proof path takes one to ten groups with 1–128 ledgers each, full width and deadlines 0–10, cutoff at most ten and requested block sum at most 4,095. The group and index are zero-based. The file carries the sender's full request.

For the standalone reader compile with `rustc --edition=2021 -O -C overflow-checks=true stop.rs`. Send one request per line. Each begins with an action, full width, comma-separated group sizes and comma-separated deadlines. A write adds the group and page. A read adds the received string. Use a dash for no bits.

~~~text
plan 6 1,4,10,12,8 3,3,3,3,3
write 6 1,4,10,12,8 3,3,3,3,3 2 9
read 6 1,4,10,12,8 3,3,3,3,3 00
read 6 1,4,10,12,8 3,3,3,3,3 001001
~~~

The reader supports up to 128 groups, size at most one million each, deadlines up to 64 and widths up to 84. A total response reports the group and stop depth. A ledger response adds the page. A wait, unused page, unassigned branch or impossible layout each has its own response. The standalone reader accepts numeric inputs beyond the concrete proof path.

## Unresolved

What if a system always reads three bits even when the total is already settled after two? How many pairs of same-total ledgers must that extra observation distinguish?
