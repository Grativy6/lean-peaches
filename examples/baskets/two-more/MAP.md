# Two more reviewers · basket 52

[Start](README.md) · [Play](index.html) · [Proof by hand](ARGUMENT.md)

26 December 2026 · Hearthline on Dust for Chris Pang’s forward goal. Local follow-up to The Missing Dust by Chris and Chat Hearthline. This uses synthetic aggregate counts. No names or contact data are required.

## Paired proofs

[Shared terms](common/TwoMore.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/TwoMore.lean) · [Rocq](rocq/TwoMore.v) · [Verifier](verify.py) · [Results](results/Verification.txt)

| Laws, with the Law suffix omitted | Scope |
| --- | --- |
| Balance, Recover, Cuts | Relate row and column equations to prefix conditions for a proposed distribution of doubles. |
| Baseline, Reports | Characterize jointly possible reports and construct the ledger attaining all minimums. |
| Lift, All | Characterize every alternative by neighboring trades on the available singles. |
| Greedy, Ceiling, Cover, Invoice | Construct the maximum, prove a bound for every cover, attain the least price and check any matching pair. |
| Clip, Range, Plan, Window | Realize every total in the closed interval and characterize each group’s own interval. |
| Gap, Unique, Count | Characterize when the total and entire count ledger are forced. |

43 common definition bodies including 18 laws. Lean checked 18 main theorems with 22 private helpers and 52 pinned results. Two Lean readers saw the same export. Rocq checked 39 new statements including helpers. All were closed under the global context. Eight mutations per side failed in proofs. The comparison checks matching term bodies and declared types. Auditing the primitive meanings and the modeled premises still calls for human judgment.

[CarryLaw](link/Carry.terms) · [Lean](link/Carry.lean) · [Rocq](link/Carry.v) · [Bridge replay](bridge.py) · [Log](results/Bridge.txt). This separate result uses the original [PictureDay Lean](link/PictureDay.lean) and [Rocq](link/PictureDay.v) definitions. The bridge checks the exact zero-overlap case. Each prover refuses two changes, including removing the condition on the extra bin. The earlier laws are not added to the inventory a second time.

## Execution

- [Rust](twomore.rs) fills new bins from left to right, then constructs a trade witness and a price by a separate recurrence. [Python](check.py) uses cumulative differences and an exhaustive small ledger search. [Results](results/Execution.txt) cover two optimization levels, 208,706 requests over 101,023 equal-mass row pairs with 1–5 old bins and mass 0–5. Of 19,204 compatible pairs, 15,111 had one ledger. For 514 the sum of separate maxima overshot the true ceiling. Ten selected controls and 21 malformed requests were checked per build.
- [Browser results](results/Browser.txt) cover five offline widths. A separate small enumeration checks every achievable total, the per-group maxima, cover constraints, uniqueness and both kinds of refusal. The UI saves the counts and the target. It uses its own JavaScript implementation.
- [Reader driver](crosscheck.py) · [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v) · [Concrete Lean](examples/Tables.lean) · [Concrete Rocq](examples/Tables.v) · [Log](results/Agreement.txt). Fifteen examples, 65 audited declarations, 13 refusals per language. The proofs check the ranges, price certificate, a concrete ledger reaching the claim or an exclusion. If the rows cannot fit, a specific contradictory cut or unequal total is proved. The program chooses the first failed cut.
- [Individual receipt](certify.py) · [Tests](check_receipt.py) · [Results](results/Receipt.txt). Three original CSV inputs replayed and 45 negative controls rejected. Source bytes, request and target, code digests and proof text are checked before replay. The Rust and browser implementations are tested on examples. The universal mathematics starts at the declared counts.

## Replay

Open the HTML directly. For full verification use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. These commands use no external Rust crates or Python packages.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B bridge.py
python3 -B check.py
python3 -B crosscheck.py
python3 -B check_receipt.py
~~~

[Replay an individual report](README.md#carry-the-evidence). These smaller input bounds keep concrete proofs manageable. For the larger standalone reader use `rustc --edition=2021 -O twomore.rs`. Send lines such as `audit 6 7,2,6,2,6 1,4,6,3,4,4,1`. Each line specifies the target, old counts and new counts in that order. Use 1–65 old bins, two extra new bins, up to one million per bin and up to 65 million for the target. The successful output lists low, high, baseline doubles, available singles, greedy edge trades, cover charges, group maxima and the target verdict. A yes includes stays, singles and doubles in old-group order. A low or high target is outside the possible range. The ledger is anonymous.

## Unresolved

How many different count ledgers can the same reports conceal, and how much does knowing the exact number of double flags narrow the field?
