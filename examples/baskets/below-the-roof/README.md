# Can you leave out just one?

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Explore the square](index.html) · [Proof map](MAP.md) · [Paired statements](common/Roof.terms) · [Rust witness](rust/roof.rs)

## Human notes

A reviewer receives part of a complete rule for dividing service allowances between two offices. They need to recover every numerical answer. With five named retirement receipts there are 31 nonempty views. Can the smallest adequate handoff really need 30 entries?

**No. For n ≥ 2, the largest possible minimum is 2^n − 1. The next largest is exactly 2^n − n.** Either every nonempty row is essential, or at least n−1 nonempty rows can be inferred together.

This counts exact grants attached to identified views under one agreed model. A compressed record may omit any number up to the available savings. A 30-row record could work. If it works at five receipts, 30 cannot be the minimum. There is no suggestion to remove any signed source material or discard who authorized an entry.

| Named units | Nonempty views | Next highest minimum | Impossible minima in between |
| ---: | ---: | ---: | --- |
| 2 | 3 | 2 | none |
| 3 | 7 | 5 | 6 |
| 4 | 15 | 12 | 13–14 |
| 5 | 31 | 27 | 28–30 |
| 17 | 131,071 | 131,055 | 131,056–131,070 |

## Try the five-unit proof

Start on **One change**. The two branches may have seen any subsets of the same named receipts. At each subset the common policy assigns all the available units, never double-allocating against any two delayed observations. A new distinct receipt increases one office’s grant by one. Write height as A’s grant minus B’s grant. Every edge of the subset cube changes that height by exactly one.

View 3 contains receipts 1 and 2. Its neighbors at views 1 and 2 have heights +1 and −1. The height at 3 must be zero. Select opposite corner **#0**, then **#5**, **#9** and **#17**. Each sits across a different square from view 3. Those five views are all forced. One is the empty view, whose grant was already fixed at zero.

## Why the gap generalizes

The previous study proves that a handoff recovers a complete valid rule exactly when it includes all rows whose values could change on their own. An individually changeable row must be recorded. No coordinated edit can escape all such observations.

**Local test.** A nonempty corner is individually changeable exactly when its neighbors are all higher or all lower. Changing a strict extremum by two in signed height moves one unit between the desks. All edges still have difference one. This preserves the global grant constraints because comparable views are connected by successive additions. If instead there is one higher neighbor and one lower neighbor, they force a unique value between them. The empty corner is fixed by definition even if it is an extremum.

**Square.** Suppose a nonempty corner X can be inferred. Choose one uphill and one downhill direction. The corner opposite X in their square is adjacent to both neighbors, so its height is also forced, at exactly X’s height.

**Counting without duplicates.** Use X itself as the first witness. Add the opposite corner just found. For each of the n−2 other directions, pair it with the chosen direction of opposite sign. Each additional square changes its own new coordinate and one of the first two. Their opposite corners are distinct from X, from the first opposite and from one another. That gives at least n forced views. At most one can be empty.

## Why both ends are attainable

1. Give A half the number of visible receipts rounded down. All even views have height zero and all odd views have height −1. Every nonempty view is essential.
2. Change just one grant. Give A one instead of zero when receipt 1 alone is visible. This raises that singleton’s height from −1 to +1. Its n neighbors now see both signs, because there is at least one other coordinate. Every other nonempty corner remains a strict extremum. Exactly n views, including the empty one, can be inferred.

The proofs in both languages construct the sharp example. They count the distinct omitted views directly using witness functions. Subtracting from the 2^n possible masks gives the table above. The formal height adds n to avoid negative integers. The display subtracts that common offset.

## Reproduce the receipt

A Rust input line is one grant digit for A per view in increasing numeric mask order. The first digit is the fixed zero. The next entries correspond to receipt 1, receipt 2, receipts 1 and 2 together, then receipt 3, and so on. The executable accepts tables up to nine receipts. The general proofs do not have that limit.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/roof.rs -o "$scratch/roof"
printf '0001\n0101\n01010111011111120111111211121222\n' | "$scratch/roof"
~~~

For the last row the response is **27 1 4 3,0,5,9,17**. Read that as 27 mandatory rows, one up direction, four down directions, and the witness masks. The program reports every up/down pair around the first nonempty inferred view. If no such view exists, it reports the count followed by “all”.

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

In the five-receipt census there are ten policies with minimum 27. Reversing a singleton in the alternating example and optionally swapping the desks gives ten candidates. Must *every* second-place policy have this form in higher dimensions?
