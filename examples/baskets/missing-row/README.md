# The missing row

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Review the policy](index.html) · [Proof map](MAP.md) · [Common statements](common/CompleteTable.terms) · [Rust](rust/table.rs)

## Human notes

Two branches share the right to use capacity as retirement confirmations arrive. The proposed policy lists only some decisions. Can a reviewer tell whether the promises can coexist? Which missing answers are inevitable? Which choices still belong to the people making the agreement?

The earlier model pays one unit for each distinct permanent retirement. At a common view X, A’s grant is a(X) and B’s is |X| − a(X). Either office’s evidence may lag. A valid policy must remain safe under all such delays and use the full amount on a common view. Each grant is a cumulative ceiling.

## Try the disagreement

One office promises A both units when receipts 1 and 2 are visible. The other promises A zero when receipts 2 and 3 are visible. Each promise works in isolation. The two views are incomparable. Neither has to be encountered after the other as receipts arrive.

Ask about just receipt 2.

- The first promise requires A to have at least one unit there. Adding receipt 1 can raise A’s ceiling by at most one.
- The second requires zero. Adding receipt 3 cannot reduce A’s ceiling.

The contradiction is visible on a row neither person wrote. A reviewer can report both incompatible rows and the missing view that exposes the conflict without deciding whose promise to change.

## A complete compatibility test

For two receipt sets X and Y, write d(X,Y) for the number of receipts in X that are missing from Y. The order matters.

A supplied table can be completed **exactly when** each grant fits the number of visible receipts and every ordered pair of supplied rows passes

**a(X) ≤ a(Y) + d(X,Y).**

Grant values are natural numbers. Include both orders. Two different values for the same set are caught even if they appear on different lines.

Necessity follows by comparing X to the shared view X ∩ Y. Adding the extra receipts to the shared view cannot increase A by more than their count. A’s grant at the shared view cannot exceed its grant at Y.

## What is forced?

Fix a query view Q. For each known row X with value v, form two numbers.

- A lower bound is v minus d(X,Q), truncated at zero.
- An upper bound is v plus d(Q,X).

Take the maximum of every lower bound and zero. Take the minimum of every upper bound and |Q|. This gives L(Q) and U(Q), including a well-defined interval for an empty ledger.

For a consistent table, **every integer from L(Q) through U(Q) is possible**. Equality of the endpoints means every valid policy gives the same answer. A forced value is a consequence of the assumptions. It does not establish that someone has agreed to the policy or signed the missing line.

The direction-sensitive distance obeys the triangle inequality. That makes both L and U globally valid functions that reproduce every supplied grant. Their companion rules for B are determined by subtraction. To obtain an intermediate value, add just that candidate as a row. The interval test is exactly the set of new pairwise conditions. Apply the existence theorem again.

Selecting values independently from multiple intervals is a different operation. Recheck the whole set of proposed rows together. The opening counterexample shows what goes wrong if you skip this.

## A concrete checker

The Rust input is one line per query. Start with the number of receipts and the query mask. Append the supplied rows as mask=grant. ID 1 uses the low bit. With three receipts the two disputed sets have masks 3 and 6, and the intersection is 2. Positions of input rows in conflict output are zero-based.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/table.rs -o "$scratch/table"
printf '3 2 3=2\n3 2 6=0\n3 2 3=2 6=0\n3 2 3=1 6=1\n' | "$scratch/table"
~~~

The first two answers force one and zero respectively. The third gives the conflict certificate “conflict 0 1 2 1 0”. The first two numbers identify the rows, the next identifies the intersection, and the final two give incompatible bounds. The last example leaves zero and one open.

The reader accepts up to 17 named units and 256 lines of evidence per query. A bad mask or malformed record returns invalid. A grant above local capacity returns the index of the offending entry. These are implementation limits. The theorem works for arbitrary finite receipt universes and ledgers.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

## Unresolved

How little evidence can two reviewers exchange before combining their partial tables? A row that looks redundant within one office might be the clearest explanation of a cross-office conflict.
