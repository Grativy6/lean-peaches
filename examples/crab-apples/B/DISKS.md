# Reading a loss at one address

[Room B](README.md) · [Interpolation in the original study](../../../examples/warning-lab/work/room-a-stripes/CENSUS.md)

## Human notes

28 December 2026. Christopher D. Pang with Hearthline in Room B. Our first comparison named the right allowance and the wrong address. For k = 1,614 at depth 9 the split at 394 loses nothing. At 138 it loses two. The original [table](../../../examples/warning-lab/work/room-a-stripes/StripeTable.lean) specifies 138. The first Rust reader put this class in the 394 arm. Run the same input against [its correction](orchard.rs) with study 116 to compare.

## A hand check

Set k to 16. Add any of 2, 4, 8 and 16. In [the 16 cases](results/011.tsv) only t = 15 fails. At k = 46 look at the address 10 modulo 128. Its two children go to addresses 10 and 138 modulo 256. The local indices give the loss by parent + 1 − left − right.

## Why two methods can check one split

The cleared binomial sum is proportional to the interpolation pencil with samples j from 0 to k and weights wⱼ = (−2)ʲ binom(k,j). Put X = a + 2ᵈT. Let N be the number of sample positions congruent to a modulo 2ᵈ. The reduced degree is N − 1 + I, where I is the last index of minimum coefficient order in

    wₐ + Σ outside j  wⱼ 2ᵈT / (a − j + 2ᵈT).

Here wₐ = 0 for a > k. In the common denominator, every outside factor is a unit after removing its power of two. Each interior factor has reduced degree one. To see why one interior term suffices, write a later interior j as a + u·2ᵈ. The binomial coefficient binom(j,a) is odd by disjoint binary digits. The identity binom(k,j) binom(j,a) = binom(k,a) binom(k−a,j−a) makes its weight strictly more divisible than wₐ. The constant wₐ bounds the order of the displayed series from above, so these later terms cannot change the leading reduction.

[Python](pencil.py) multiplies primitive linear factors in integers. It skips that work if the lowest outside linear terms cannot cancel, or if the constant dominates. Terms with j ≥ the cutoff cost at least the cutoff. A tie in the first powers that cancels triggers a direct product with increasing cutoff. [Rust](series.rs) inverts odd parts and sums the geometric expansion modulo 2⁶⁴. A common sign per power does not affect its order. Both stop on inadequate precision.

In the full-tree census the root degree is k. At degree zero there is no root and at one there is a single root. At larger degrees the count follows both child disks. Python totals lost degree, Rust counts survivors or records the splitting nodes. Subtracting child degrees from the parent cancels N and leaves I + 1 − I₀ − I₁. These are computational uses of the existing disk model. Both readers share the interpolation and reduced-degree interpretation.

## A second mistake both readers accepted

[FourReadings.Keys](../../../examples/pairs/first/room-b/four-readings/common/FourReadings.terms) has separate 11-bit rows 571 and 1,595. My first Python input had 571 at **10** bits and kept 1,595 at 11. This was easy to miss because the second, wider [stripe list](../../../examples/warning-lab/work/room-a-stripes/StripeTable.lean) really does use 571 at 10 bits.

Try a remainder of 1,595. Subtract 1,024 and it is 571. So the 10-bit row accepts *both* original 11-bit classes. Keeping the second class separately makes its eight representatives below 16,384 appear twice. Converting the list to a set erases the evidence.

| Test | First input | Correct input |
| --- | ---: | ---: |
| Named rows | 29 | 29 |
| Distinct endings accepted | 975 | 975 |
| Assignments to rows, with repeats | 983 | 975 |
| Endings named twice | 8 | 0 |

Even exhaustive agreement on membership cannot tell those lists apart. The [input audit](verify_keys.py) compares the actual keys to the source, reconstructs the error in memory, checks all 16,384 verdicts and locates the eight double assignments. The original erroneous assignment is reconstructed in memory. The corrected reader keeps the two lists distinct.

Run from the repository root using `python3 -B examples/crab-apples/B/verify_keys.py`.

## Unresolved

A local loss gives a lower bound on the total deficit. A single split with no loss cannot establish fullness. The 29-key and 21-class screens deliberately report different sufficient tests.
