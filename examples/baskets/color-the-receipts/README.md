# Paint the receipts

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Paint a cube](index.html) · [Proof map](MAP.md) · [Common terms](common/Paint.terms) · [Independent counters](compare.py)

## Human notes

A customer needs a rule for sharing retired service capacity between two offices. Confirmations can arrive out of order. A good rule must never double-spend the freed units when the desks know different subsets, and must allocate exactly the freed amount when they see the same set.

**Every such two-office rule is equivalent to a proper three-coloring of a cube of receipt subsets, with the empty corner fixed.** The offices and receipt labels are fixed. The rule is a pair of total allowances. It assumes every receipt represents one distinct, permanently retired unit and that earlier use counts toward the total.

Try rule 17 in the three-receipt viewer. Deliver IDs 1, 2, 3. The next units go to B, A, B. Reverse the first two receipts. The units now go to A, B, B. Either way the final allocation is one for A and two for B. Click a corner and make its color equal to a neighbor. The display stops assigning rights until the edge is repaired. The exercise edits a proposed rule. It does not switch a live policy or erase any prior spending.

## From a rule to a coloring

Each view S is the set of visible receipts. Its neighbors differ by one receipt. These are the corners and edges of the n-dimensional cube. In the previous study we proved that a safe and exact policy can be described completely by A’s grant a(S).

- A starts at zero.
- Adding a distinct receipt increases A by zero or one.
- B receives the remainder |S| − a(S).

Color a vertex by **(|S| + a(S)) modulo 3**. Use 0 for green, 1 for gold and 2 for blue. The empty set is green. Every edge in the direction of adding a receipt changes color. A step forward around the color cycle gives the new unit to B. A step backward gives it to A.

## From a coloring to a rule

Fix the empty corner at green and require only that neighbors differ. Read the direction of each color change. Why should a different sequence of receipt arrivals give the same allocation?

Look at two routes around a square from the same corner to the opposite one. Both routes add two receipts. A may gain 0, 1 or 2 units. The difference of endpoint colors fixes 2 plus A’s gain modulo three. All three gains have distinct residues, so the two routes must agree.

Swapping two consecutive additions changes only one square. Any two orders of the same receipts are connected by such swaps. Hence the allocation depends only on the final set. The formal proof builds a reader in increasing bit order, uses the square identity to establish its behavior on every edge, then propagates the result to arbitrary comparable views.

The two transformations are inverses pointwise. Restoring a grant and restoring the colors are separate claims, as is agreement of the companion grant to B.

## A useful failed extension

Try a four-color cycle 0, 1, 2, 3 around one square. Between 0 and 2 one route goes forward twice and the other backward twice. Both satisfy the local neighbor rule but imply different gains under this direction convention. The failure is specific to that attempted extension.

## Count three ways

| Receipts | Views | Proper pinned colorings | A’s endpoint histogram, 0 through n |
| ---: | ---: | ---: | --- |
| 0 | 1 | 1 | 1 |
| 1 | 2 | 2 | 1, 1 |
| 2 | 4 | 6 | 1, 4, 1 |
| 3 | 8 | 38 | 1, 18, 18, 1 |
| 4 | 16 | 990 | 1, 166, 656, 166, 1 |
| 5 | 32 | 395,094 | 1, 7,579, 189,967, 189,967, 7,579, 1 |

1. The unchanged [Rust grant enumerator](rust/desks.rs) uses possible integer allowances at each subset and checks their permitted increases. It has no coloring rule.
2. [Rust color enumeration](rust/colors.rs) assigns colors on the even vertices only and counts remaining choices independently at the odd vertices, exploiting the bipartition of the cube.
3. [Python](check.py) enumerates every proper coloring directly. Only after finishing a coloring does it read the grants, comparing all incoming edges at each corner and repainting every vertex.

These numerical counts are finite evidence. The bijection itself is proved in both languages for arbitrary n. We count colorings with a fixed root, keeping the orientation of the cycle and the receipt labels. Equivalent-looking tables under renaming are still distinct entries.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B compare.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

## Unresolved

What if a reviewer sees only part of the grant table? Can the missing entries be completed in a way that respects every already accepted row? Can the reviewer tell when a particular missing answer is forced?
