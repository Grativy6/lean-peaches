# Which rows must stay?

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Open the reader](index.html) · [Proof map](MAP.md) · [Common terms](common/Keep.terms) · [Rust](rust/select.rs)

## Human notes

Suppose the branches already have a complete, valid rule for splitting a service allowance from delayed retirement receipts. Which entries must a handoff include for a recipient to reconstruct exactly the same rule?

**Keep the rows that can change individually.** Nothing else is required for exact mathematical recovery. Every such row is necessary. These statements concern a copy of the numerical table under the shared model. They do not justify deleting or altering source records, evidence, signatures, assent or history.

## Try the minimum

The viewer starts on rule 17 from *Paint the receipts*. A value pair is A’s ceiling followed by B’s at that view. The original table stays visible at the right. A recipient given the four marked rows can recover the rest, including the empty origin. Withhold one essential row. The display identifies a different valid whole policy that changes just that row.

Select another rule and repeat. Some valid three-unit policies need only one nonempty row. Two of them need seven. No policy in this finite exercise needs exactly six.

## What is counted?

One view is a subset of the n named receipts. A retained row names its view and A’s exact integer grant. B’s grant at a common view follows by subtraction. Duplicating an entry neither helps nor hurts mathematical recovery. The answer is a family of required views. It is not a bit count for transmitting the entries, a minimum number of arbitrary queries or a claim about the legitimacy of a policy.

The original rule must already be safe under arbitrary delayed subsets and exact at every common view. A recipient knows these restrictions and n. A row is essential if a different valid policy can agree everywhere except at that view. The proofs show that testing a single unit up and down is sufficient for this definition.

## Why no joint change can hide

For a receipt set X, write f(X) for A’s allocation in the reference policy. Let d(X,Y) count the receipts in X but absent from Y. Every valid policy satisfies f(X) ≤ f(Y) + d(X,Y). This is exactly the [previous compatibility rule](common/CompleteTable.terms) with a zero root.

Give each view height **n + 2f(X) − |X|**. This is n plus A’s grant minus B’s grant. If a distinct Y satisfies f(Y) = f(X) + d(Y,X), then its height exceeds that of X by the number of coordinates on which they differ.

Now suppose a competing valid policy g gives A less somewhere. Choose such a place X with maximum reference height. The grant f(X) must be positive. Could lowering f(X) by one invalidate any bound? That would require a distinct Y with f(Y) = f(X) + d(Y,X). But then g(Y) ≤ g(X) + d(Y,X) < f(Y). That is a higher discrepancy, contradicting the choice of X. Lowering this one row is therefore legal.

If g instead gives A more at a row, choose a discrepancy of that kind with minimum reference height. The same argument with inequalities reversed permits a one-unit increase there. Either kind of difference must reach an individually changeable row.

Consequently agreement on all essential views forces the entire table, even if a competing editor changes many other rows together. Conversely, omitting any essential view admits the one-row alternative by definition. This makes the set of essential views the unique inclusion-minimal set for the exact recovery question.

## A small executable

Enter the A allowances in numeric subset order, one digit per row. The number of entries is a power of two up to 512. Each binary index lists the receipts present. The empty entry is always first. The program outputs + where one extra unit is possible, − where one less is possible, and a dot for the other rows. An invalid table is rejected. No data is written back.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/select.rs -o "$scratch/select"
printf '0111\n0110\ncount 3\ncount 5\n' | "$scratch/select"
~~~

The executable tests changes against the neighboring positions. Full validity can be checked on these edges because any comparable pair is connected by a sequence adding one receipt at a time. The reported counts use labeled views, with no quotient by symmetries.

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

The five-receipt inventory has policies requiring 27 rows and two requiring all 31, but none requiring 28, 29 or 30. What prevents a policy from leaving out only one or two rows? The finite census alone does not explain the general case.
