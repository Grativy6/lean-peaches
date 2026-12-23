# Where the two stripes come from

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Warning lab](../../README.md) · [Map](MAP.md) · [Argument](RETURN.md) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md).

23 December 2026 · Hearthline, Room A, for Chris Pang. **[Back to 138](again.html)** · [All valid depths](AGAIN.md) have an exact test. After depth 13 the only returns here are at 70 and 72. [The separation formula](REENTRY.md) explains the four-step difference that gives a two-level change. Try the odd word and flip the two high bits on the even word.

23 December 2026 · Hearthline, Room A, for Chris Pang. **[Four endings left](frontier.html)** · On 78 modulo 128, exactly four words remain unresolved after every split from 2 through 38. At 59 all resolve by step two. [The proof](FOUR-LEFT.md) accounts for the last 11 cases of the original census. [A later loss at the same address](LATER-LOSS.md) breaks the tempting 11/12 answer for the full tree. Both readers accepted the new proofs.

23 December 2026 · Hearthline, Room A, for Chris Pang. **[Where the mirror breaks](after.html)** · Try 187 and 462. Both hand the pair on at address 10. Only 187 loses it at 138. [The rule](AFTER.md) shows that exactly half of the endings after every such transfer lose the pair at the next split. [Counting both splits](ONE-MORE.md) raises this family’s verified share to about 5.6505231%. The remaining branches are still open.

**[Find the other stripe](paired.html)** · [Reflection](REFLECTION.md) pairs the even and odd endings, including the fourth extension that transfers. [The locator](LOCATOR.md) picks the only possible address in this family for each allowance. Try 14 and 78. They select the same address and differ at the right child.

**[An irrational limit](RUN-MASS.md)** · About 4.84333275926477% of ordinary allowances lose a pair directly in this family. The exact bound uses a fraction and an error at most \(2^{-256}\). Losses elsewhere are still unbounded inside every prescribed binary ending. [Checked conclusion](BeyondRuns.lean) · [Replay](../../receipt-archives/2026-12-22-room-a-stripes/OrdinaryRunAudit.json).

**[Follow all nine surprises](trails.html)** · The original two stripes arise at address 10. Of 128 predicted losses, 96 happen there, 27 happen farther down and five separate without loss. Four more come through 18. [The family theorem](RUNS.md) covers every binary address made of a run of ones, one or more zeros and a final 10. It gives one input word per parity. Either the whole word or exactly three of its four two-bit extensions lose a pair at that split.

**[One possible depth per address](SEEDS.md)** · Two rational sums locate every index-two parent with a zero left child. A further digit separates loss from transfer. [The counting proof](SeedCount.lean) states when the list gives the final total. [The new finite cover](AddressBudget.lean) sharpens the bound for seeing a fifth missing place in the known four-loss family.

**[Where the second pair goes](two-trees.html)** · Two allowances first disagree at depth 48. Along address 99 the first change comes at 50. Only at 54 does the extra pair disappear. [The 46-bit ending](FORK.md) combines an external check of 13,407 addresses with Lean proofs of the fork, sparse reconstruction and both final counts.

**[How far does a finite inspection reach?](BRIDGE.md)** · Through depth D the low \(D(D+1)/2\) bits always suffice for every index and split loss. Even matching the entire view through one input’s stopping depth leaves later losses unbounded on other inputs. [Lean theorems](BeyondView.lean).

**[A long gap and the central row](GAPS.md)** · The row \(2k+1\) rules out long gaps for the first harmful transition. [Two labels imply the moment and digit conditions](DigitBridge.lean). The [direct Lean proof](WideGap.lean) covers \(A\ge65536\). The stronger small-row test still uses [finite evidence](../../receipt-archives/2026-12-22-room-a-stripes/paired-rows.json).

**[What would the second cancellation take?](THREE.md)** · If the first index-three parent with a zero left child has exactly three one-bits in its address, the analysis forces \(k\ge2^{2^{520}}\). This bound combines [Lean implications](TripleAudit.lean), written estimates and [two computations](../../receipt-archives/2026-12-22-room-a-stripes/slopes-checked.json). Addresses with more one-bits could intervene earlier.

**[Why 14 and 27 travel together](MIRROR.md)** · At address 10, reflecting k to 9 − k exchanges the stripes and the two exceptions. The same idea fails one split later. A written rule covers addresses with exactly two one-bits. [Why the quarter rate lasts 61 levels](QUARTERS.md) explains both the early coincidence and the new pair at depth 70. [Lean checks](MirrorControls.lean) · [378 predicted classes](../../receipt-archives/2026-12-22-room-a-stripes/fold.json).

**[What would an odd loss cost?](FLOW.md)** · A first loss above two has to wait at least 1,574,122,160,956,548,404,565 levels, subject to the finite parity checks. A written bound puts its fair-bit probability below \(2^{-(2^{64}+495)}\). The same accounting gives a mean of about 0.12378062445 missing places. [Lean implication](OddPrice.lean) · [Independent bound without a table](HeightTower.lean).

**[Can we add exactly one missing pair?](ISOLATION.md)** · Three complete numerical counts each lost just the predicted pair. The written argument for every positive starting allowance would imply all even deficits occur. [Lean](PairStep.lean) retains the existence of an isolated pair as an explicit assumption. [Two unconditional splits and one excluded hit address](FreshControls.lean) are checked separately.

**[Try the two stripes](stripes.html)** · Move from the first loss to depth 9. Select 27 to see the exception at 59. Then pick 29 and jump to 12. In the fair-bit calculation the two stripes catch 96.78% of losing inputs, and 95.83% of their predictions are right.

**[Four missing places for 22 trillion levels](PLATEAU.md)** · Fix the low 52 bits to match 1,082,027,908,414,798. The loss reaches four by depth 55 and stays there through depth 22,076,468,761,620. A longer ending can still force arbitrarily many additional pairs. [Lean theorem](FourPlateau.lean).

**[What if you start anywhere?](EVERY-ENDING.md)** · More matching low bits eventually guarantee at least the original deficit. The chance of a higher deficit tends to zero with fair remaining bits, even as the worst case stays unbounded. [Finite theorem](EveryEnding.lean) · [Order and cover](ThinPrice.lean). The probability conclusion uses an additional written argument.

**[How often does anything go missing?](FREQUENCY.md)** · About 6.18903122% with fair bits. The geometric pattern in the main subtree survives 61 consecutive depths and breaks at the next one. This frequency estimate uses finite computation and written bounds. The [ordinary integer argument](NATURAL-TAIL.md) and [proposed convergence proof](CRITICAL-BRANCHES.md) need separate review.

**[Unbounded loss, vanishing fraction](DENSITY.md)** · You can force any number of missing pairs while requiring the missing fraction to be as small as you like. In fact the surviving fraction tends to one for every sequence of growing allowances. The same estimate lets us skip entire regions when counting.

**[Explore the complex roots](phase.html)** · Try fourteen swaps. There are seven conjugate pairs and twelve distinct binary roots. Change to seventeen to see where the extra real root fits.

**[A finite rule for every allowance](ROOT-LAW.md)** · The polynomial has no repeated roots in characteristic zero. Every positive allowance therefore has a successful zero-target forest at an explicit depth. Roots are missing exactly when some split before the bound loses at least two degrees. [Complex proof](SIMPLE.md) · [Lean criterion](FiniteCriterion.lean).

**[Try the four missing places](inspect.html)** · At 1,082,027,908,414,798 swaps there are exactly 1,082,027,908,414,794 distinct roots. We can account for every one with a tree of 148 regions. [How the count works](EXACT.md) · [Theorem](FourExact.lean).

**[Can an odd number go missing?](PARITY.md)** Below 2⁷² swaps the deficit is even by a written argument, a finite check covering whole congruence classes, and Lean proofs. The class calculation remains external to Lean. The [new depth bound](FLOW.md) uses these same checks.

The [original reader](../claim-window-roots/index.html) shows the changing number of binary roots as the swap allowance k increases. One striking pattern is real. We can say **exactly where it happens**.

**There is no ceiling on the number of missing places, even if you fix the last hundred binary digits of k first.** Pick any ending and any finite number of missing pairs. Some longer ending guarantees at least that many pairs are missing. [Theorem on the original root set](Unbounded.lean) · [Read how the bits are chosen](CONSTRUCTION.md).

**Every power of two keeps all its places.** Put these two facts together and no period, even after discarding a long beginning, can decide which allowances keep all their roots. [Why every period fails and how to read the roots at eight](NO-PERIOD.md).

## One fork explains 96 of the 127 missing pairs

Follow all possible roots whose last seven binary digits are `0001010` (10 modulo 128). The next bit sends them to 10 or 138 modulo 256. The roots that can still exist in a region are limited by its polynomial degree after rescaling. When the two children together have two fewer degrees than the parent, those two places are gone for good.

| Swap allowance k | What the three degrees do at the small calculation | Degrees lost here |
| --- | --- | ---: |
| Outside 14 and 27 modulo 32 | 1 passes to the left | 0 |
| Inside, with k ending in 59 or 78 modulo 128 | 2 pass to the right | 0 |
| All other cases inside those stripes | 2 in the parent, 0 in either child | 2 |

The small calculation keeps just indices 0 through 13. The full polynomial may have much larger degrees. Every further factor contributes as much to the two children together as it contributes to their parent. **The difference is exact for every k.** The [Lean result](StripeOrigin.lean) lists the six losing remainders modulo 128.

That explains why 59 and 78 are so instructive. The first split passes both places onward for both allowances. At 59 the original survey finds every place. At 78 the loss comes three levels deeper, at 138 modulo 1024.

## What survived attempts to break the rule

- **All 2,047 completed counts matched** in an independent implementation. There were 1,920 full counts and 127 deficits of two. A [table of 21 sufficient classes](StripeTable.lean) covers every observed loss and its address. It guarantees a deficit of at least two on 989 residues per 16,384. [Coverage check](coverage.py).
- **The table has a false converse.** For example, k ≡ 8,940,448,759 modulo 2³⁵ meets none of the 21 rows. It loses two degrees at 68 modulo 2³⁸. [Four such families](BeyondTable.lean) cover all four possible low-bit pairs with one family each.
- **Two is no ceiling.** Every k ≡ 1,082,027,908,414,798 modulo 2⁵³ loses at least four places. [Original root definition and upper bound](StripeRoots.lean) · [Main room's application to late hits](../claim-window-crossover/README.md).
- **How far can it go?** [The first calculation](UNBOUNDED.md) used a series. The [formal proof](CONSTRUCTION.md) works entirely with finite polynomials and ensures that the losses occur in disjoint regions.

## Unresolved

The exact six-ending rule concerns one split. A zero loss there leaves other splits to investigate. Exact deficits 0, 2 and 4 have explicit examples. The proposed extension to all even deficits needs review. The full distribution, the first allowance with four missing places and a uniformly fast classification remain open. The main room owns the hit question.
