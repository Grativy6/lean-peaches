# The Missing Dust · basket 51

[Start](README.md) · [Play](index.html) · [Hand proof and examples](RETURN.md)

26 December 2026 · Hearthline on Dust for Chris Pang’s local forward room. Seed by Chris Pang and Chat Hearthline. This is a local study, with invented data.

## What was checked

[Shared statements](common/PictureDay.terms) · [Primitive definitions](common/Vocabulary.txt) · [Lean](lean/PictureDay.lean) · [Rocq](rocq/PictureDay.v) · [Verifier](verify.py) · [Log](results/Verification.txt)

Counts are functions from natural-number bins to natural-number masses. Panel size n restricts the old row to 0 through n and the new row to 0 through n+1. Outside values are ignored. A prefix of length i excludes bin i. Subtraction on naturals stops at zero. Fits checks both bounds and total mass before interpreting a difference as an actual cell.

| Paired law names | What they buy |
| --- | --- |
| Crossing, Necessary, Build, Compatibility | Reconcile the reports exactly when all the cumulative cuts and total mass work. |
| Recover, Unique | Recover silent and speaking counts uniquely on the observed bins. |
| Omit, Projection, Random | Fixed removal agrees with uniform deletion exactly under within-bin proportionality. Uniform deletion constructs a ledger on N copies, one per possible departing name. |
| Interval, Atoms, Sharp | For two originals the precise number of disagreements can be any integer between the two bounds. Eight nonnegative pattern counts witness attainability. Read bits as Peach, Pear, Bell from left to right. |
| Copy, Reverse, Clash, Fork | Perfect copying recovers the old row by folding the middle bins. Recovering the new row requires a split. Both removal formulas agree under copying only when the new middle bins are empty. |
| Dust | The given rows agree with uniform removal. Exactly 21 units have Bell alone. Every integer from 36 through 108, and no other, is realized. |

Each name ends in Law. There are 42 shared bodies including 17 laws, four private Lean helpers and 20 new Rocq proofs including helpers. The Lean export includes 52 pinned results. Both Lean readers checked that same export. The separate Rocq development passed its assumption checks and rocqchk. Eight deliberate changes failed on each side, including making the minimum exclusive. The verifier compares shared text and types and pins earlier source modules. Readers must still check the meanings of the primitive dictionaries. This is a pair of proofs with a common specification, not independent discovery or a formal translation of kernels.

## Where implementation checks begin

- [Rust](panel.rs) carries speaking counts forward. [Python](check.py) uses cumulative sums. [Execution](results/Execution.txt) compares both optimization levels on 172,731 equal-total pairs for zero through four old reviewers and mass up to six. Exactly 12,173 pairs fit. All 12,870 three-name populations of mass up to eight give 3,003 distinct row pairs. Eight selected inputs and 19 malformed requests were also tested per build.
- [Offline UI](index.html) · [Browser results](results/Browser.txt). Five viewport widths, all 73 disagreement positions, and a separate browser enumeration of 16,071 small row pairs. The printed [picture](example.pdf) uses a minimum-disagreement witness. The conditional model gives a different ledger.
- [Generator](crosscheck.py) · [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v) · [Concrete Lean](examples/Tables.lean) · [Concrete Rocq](examples/Tables.v) · [Log](results/Agreement.txt). Fifteen requests, 49 audited declarations, nine targeted refusals per language. On failure the proof establishes a specific contradictory cut or unequal totals. The program chooses the first cut.
- [Individual receipt](certify.py) · [Comparison checks](check_receipt.py) · [Log](results/Receipt.txt). Three CSV files replayed. Thirty-six negative controls include changing only the bytes of the input and putting an old proof beside the wrong report. The input conversion and executable are tested on examples. The general proof starts at the declared numerical rows.
- [First and folded envelopes](envelopes.py) · [Exact examples](results/Envelopes.txt). Ordinary mathematical arguments and exact arithmetic. The probability model and the account of why somebody might speak are outside the 17 paired laws.

## Replay

Open the HTML directly or use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with standard library and rocqchk, and rustc 1.99.1. No external Python packages or Rust crates are needed.

~~~sh
python3 -B envelopes.py
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
~~~

To use the standalone Rust reader, compile with `rustc --edition=2021 -O panel.rs`. Send one line such as `audit 76,72,44 55,63,45,29`. Counts are unsigned decimal integers. The Rust reader accepts 1–65 old bins and one additional new bin, each up to one million units. On success the columns give silent counts, speaking counts, random deletion numerators over the old row length, comparison and the two-name disagreement range where applicable. The narrower [paired input](README.md#try-your-own-counts) keeps standalone concrete proofs small.

## Unresolved

Two new witnesses can hide how the counts moved. Given both rows, what range of cases could have gained both voices, and when does just one ledger survive?
