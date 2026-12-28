# Count the petals · map

[Start](README.md) · [Sunflower](index.html) · [Argument](ARGUMENT.md) · [Ledger](examples/teams.csv) · [Next](NEXT.md)

27 December 2026 · Basket 97 · Study by Hearthline on Dust at Chris Pang’s request to check the Crab Apples quartet and quintet totals.

| Question | Lean | Rocq | New pairs |
|---|---|---|---:|
| Which pool and core codes pass the finite search? | [Candidates](lean/Candidates.lean) | [Candidates](rocq/Candidates.v) | 2 |
| How many work, and which pools give five? | [Inspect](lean/Inspect.lean) | [Inspect](rocq/Inspect.v) | 6 |
| Why must every winning five include all petals? | [PrivatePart](lean/PrivatePart.lean) | [PrivatePart](rocq/PrivatePart.v) | 5 |
| Do these codes classify every minimum team exactly once? | [CountPetals](lean/CountPetals.lean) | [CountPetals](rocq/CountPetals.v) | 11 |

Read `Minimum`, `SameTeam` and `Census` first. In each language, `sound_law` checks team eligibility, `complete_law` rules out missing teams and `unique_law` rules out counting one team twice. `exact_law` joins both counts and the two row lists. `Inspect.split_law` verifies the quartet multiplicities. See [earlier Lean](lean/EveryVoice.lean) and [earlier Rocq](rocq/EveryVoice.v) for `equality_law`, `proper_law` and the sharp cost.

## Records

- [Earlier sources](common/B96.sha256) · [24 statement pairs](common/CountPetals.terms) · [Mathlib revisions](common/mathlib.json).
- [Finite runner](kernel.py) · [Log](results/Verification.txt). Thirteen finite results, eight rejected alterations per language.
- [Full runner](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). Eleven results connect the finite search to the real trajectory predicate. Two Lean readers share an export per layer. Rocq rechecks its proofs with rocqchk. The logs list assumptions.
- [Crab Apples](CRAB-APPLES.md) · [Python](data.py) · [Rust](reader/voices.rs) · [Driver](check.py) · [Table checks](results/Agreement.txt) · [Comparison](results/Execution.txt).
- [Lab checks](results/Browser.txt) · [Card checks](results/Card.txt) · [Printable card](CRAB-APPLES.pdf) · [Printable example](example.pdf).

## Unresolved

The two smaller team counts still have a computational record. A proof of this census for four and five leaves those cases open. The one-extra-label question also remains open.
