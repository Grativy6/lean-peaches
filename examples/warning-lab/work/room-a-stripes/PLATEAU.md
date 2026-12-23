# Four missing places for 22 trillion levels

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Guide](README.md) · [Original 148 regions](EXACT.md) · [Frequency](FREQUENCY.md) · [Lean inventory](PlateauAudit.lean).

[Replay by both readers](../../receipt-archives/2026-12-22-room-a-stripes/PlateauAudit.json) · [What holds for any starting allowance](EVERY-ENDING.md).

**Later on 22 December.** [The new bound](SEEDS.md#5-beyond-the-known-four) lowers the fair-bit upper bound for an additional loss to \(2^{-11\,258\,999\,068\,000}\). [AddressBudget](AddressBudget.lean) verifies the common finite covers and their sizes. Summing the weights is a written step. The original argument below remains the record of the earlier estimate.

Fix the low 52 bits of the allowance to be those of \(K=1\,082\,027\,908\,414\,798\). At this ending, **two pairs have disappeared by level 55. The total cannot change for the next 22 trillion levels.** Yet there is no upper bound on how many places can disappear eventually, even with these 52 bits fixed.

Here are the different kinds of evidence.

* [FourPlateau](FourPlateau.lean) proves in Lean, for every natural k in this class and **every** \(55\le N\le22\,076\,468\,761\,620\), that the sum of the losses at depths \(0,\ldots,N-1\) is exactly four. Any larger distinct-root deficit requires an index-two parent at an address at least \(2^{50}\), with left index zero, before the resultant horizon. [Unbounded](Unbounded.lean) supplies arbitrarily large deficits in this same class.
* [This independent finite test](plateau_check.py) checks the early splits by a different route. [Output](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/plateau.json).
* **With fair remaining bits, the conditional probability of ever losing more than four is positive and less than \(2^{-220\,000\,000\,000}\)** by the written argument in section 4. It uses [Lean order bounds](LargePrice.lean) and the polynomial reduction from [the frequency study](FREQUENCY.md). It needs neither the 1,277-class census nor the proposed ordinary-density limit.
* For ordinary allowances in this class, the same upper bound on the **upper limiting proportion** uses the additional [first-representative argument](NATURAL-TAIL.md). The existence of an ordinary limit has its own [proof attempt](CRITICAL-BRANCHES.md).

A level is the number of binary address digits read. It measures precision, independently of the number of swaps. A root is a possible position. This study does not determine extra hits.

## 1. What has to go wrong for another loss?

Use \(L=D+1-I\), where D is the normalized polynomial degree on the address disk and I counts interpolation indices there. The loss at a split is \(1+L-L_0-L_1\), with left and right indices \(L_0,L_1\). It is nonnegative and cannot be one. At depth at least 50 the right index is positive, so the left index cannot increase.

Suppose \(L\le2\), with \(L\le1\) required also when the address is below \(2^{50}\). These two bounds pass to the children, with zero loss, unless \(L=2,\ L_0=0\). Indeed if \(L=2\) and both children are positive, they sum to two or three. Two would give a single loss. For \(L\le1\) positivity on the right and the no-single rule suffice. Every new right address is already at least \(2^{50}\).

Thus the only relevant failure is a [seed](FutureLoss.lean) at a large address. A zero left index at depth \(i+1\) requires
\[
 a\le k,\qquad a\le(i+1)(r+1),\qquad r=\lfloor\log_2 a\rfloor.
\]
For \(r\ge50\) we have \(22\,076\,468\,761\,620(r+1)<2^r\) by starting at 50 and doubling. Hence the parent depth i is at least \(22\,076\,468\,761\,620\). [Distant](Distant.lean) proves these steps. The number is a lower bound on when the next loss could occur. No example attaining that depth is claimed.

## 2. How to start the argument without visiting every address

The [old certificate](ExampleTree.lean) covers all addresses by 148 regions, each with a small cutoff c. We can reuse the tree, with three details to check.

1. Keep the short polynomial’s degree and, when linear after reduction, its one reserved address. The change bound on the weights gives the required coefficient congruence. Two constant leaves at depth 55 use **both** extensions to 53 bits. At 52 bits the general bound alone would miss the required precision there.
2. At 45 modulo 64 the original 50-bit reserved address was \(1\,090\,715\,534\,753\,837\). That was larger than K but below \(2^{50}\). Increase the cutoff from 96 to 98. At 51 bits the certified address becomes \(2\,216\,615\,441\,596\,461\), above the threshold. The old and new contributions to the tally are equal. [WideTree](WideTree.lean) checks this replacement and the precision test on the original tree.
3. Several indices can now share a word at the chosen width H. Each new factor adds one degree exactly where it adds one interpolation index. Thus for every H-bit word in the region,
\[
 D_k+I_c=I_k+D_{\mathrm{short}}.
\]
Here the short polynomial uses the **actual k** in its weights and stops at c. [SampleFlow](SampleFlow.lean) proves the identity without a size bound on k.

At the chosen width, between 50 and 55, the short degree is at most one. A short degree of one has its address either at most c or at least \(2^{50}\). In the first case \(I_c\ge1\). Therefore the identity gives both index bounds of section 1. [StableLayer](StableLayer.lean) proves the transfer and the local count.

The count adds back up the tree. A leaf contributes one reserved position if linear and subtracts one if it contains an early index at or below its cutoff. There are 44 reserved positions and 49 early indices. The root degree is k, with \(k+1\) sample indices, giving
\[
 \text{loss}+k+1+44=k+49.
\]
[FourPlateau](FourPlateau.lean) proves this identity up to any horizon with no earlier large seed. [The exact root theorem](FiniteCriterion.lean) then makes such a seed necessary for any deficit above four.

## 3. An independent check of the small end

The [replay](plateau_check.py) uses the moment search and integer products of [the parity check](PARITY.md), independently of the 148-region proof. It tests all addresses through depth ten. At and beyond ten it keeps both children when the parent might have index at least two, or might have index one at \(a\le55\rho(a)\), where \(\rho\) counts one-bits. To see why this suffices, an index zero stays zero along left turns. A skipped one can produce a two only on the right and only if the left is zero. For this it would need \(a\le55\rho(a)\). Any skipped right address is at least 1,024 and too large for that inequality. A skipped zero or one has zero loss.

The program checks 24,110 one-sample and six two-sample cases. It verifies compatible parent and child labels on all eight lifts to 55 bits, including coverage and no overlap. Each input class covers all its higher bits by the finite-difference check.

| Depth | Addresses possibly at index two | Below \(2^{50}\) |
| ---: | ---: | ---: |
| 50 | 44 | 44 |
| 51 | 44 | 23 |
| 52 | 44 | 11 |
| 53 | 44 | 8 |
| 54 | 46 | 7 |
| 55 | 50 | 0 |

At these levels the maximum index is two. The only losses before depth 55 are at 138 modulo 256 and 99 modulo \(2^{54}\), two each. This calculation tests the same claim from a different direction. The Lean proof does not consume the program’s tables.

## 4. How rarely can the total change?

Fix a block \(2^r\le a<2^{r+1}\), \(r\ge50\). Take \(s_r=220\,000\,000\,000+8r\) and \(T_r=\lceil2^r/(r+1)\rceil-1-2r\). [LargePrice](LargePrice.lean) checks
\[
 (1+3r+2rs_r)(r+1)<2^r,\qquad r+2rs_r<T_r .
\]
The second inequality follows from the first by integrality. A seed gives \(v(H_a(k))\ge T_r\) by [the linear moment test](FREQUENCY.md). The same proof as section 5 there, now retaining \(s_r\) extra bits instead of \(7r\), covers this event on each parity disk by at most \(2r\) words. In detail, truncate before \(2T_r\), clear denominators by a common order g, and use degree at most \(2r\) and initial common order at most \(g+r\). The target order \(g+T_r\) exceeds \(g+r+2rs_r\). These are precisely the hypotheses of [large_cover](LargePrice.lean). The reduction of the rational sum to this polynomial remains a written step.

The two parities together cost at most \(2r\,2^{-s_r}\) per address. There are \(2^r\) addresses. Conditioning on our ending costs at most another \(2^{52}\). Thus the conditional probability is at most
\[
 2^{-220\,000\,000\,000}\cdot 2^{52}\sum_{r\ge50}2r\,2^{-7r}
 \ <\ 2^{-220\,000\,000\,000}.
\]
Indeed the series is at most twice its first term. No integer with 220 billion bits is needed to do this comparison.

For a finite depth, the event of a total above four forces one of these seeds by [four_until_seed](FourPlateau.lean). All the events to that depth are periodic, so the same implication holds for fair bits. Pass to the increasing union. Positivity follows because some natural allowance in the class loses at least six by [unbounded_in_class](Unbounded.lean). Its depth witness uses only finitely many bits and has positive probability.

For ordinary prefixes first take the unconditional bound on seeds with \(2^{50}\le a<2^{m/2}\), where \(2^{m-1}<X\le2^m\). The at most \(4r\) progressions per address give an additional \(O(m2^{m/2})=o(X)\) first members. For \(2^{m/2}\le a\le k<X\), use [assertion (1)](NATURAL-TAIL.md). Dividing by the limiting fraction \(2^{-52}\) of allowances in the family gives the same conditional upper bound. No assertion about how large X must be follows from this proof.

## 5. What could a person certify by asking for bits?

Imagine the sender has supplied the 52-bit ending but has given no upper bound on k. They will answer queries for individual higher bits, in any order. The positions can depend on earlier answers. There is no separate length marker.

* **At least four** is already certified.
* **Exactly four** cannot be forced by any consistent finite list of answers. Fill in the gaps up through the largest queried position. [Unboundedness](Unbounded.lean) gives a longer ending compatible with that whole list and forcing at least six. This includes answers obtained by querying K itself. The [exact calculation at K](EXACT.md) uses knowledge of the whole integer.
* **More than four by a specified finite depth** requires **over 220 billion additional distinct bits** on any sound accepting transcript. Fix the transcript. Every input satisfying it follows the same decisions. Fixing t extra bits takes conditional mass \(2^{-t}\), regardless of how high their positions are. A fixed-depth loss is a finite-bit event. If every natural input following the transcript has that loss by the given depth, the entire cylinder does, since every finite bit pattern has a natural representative. The probability bound forces \(t>220\,000\,000\,000\).

For a certificate allowing the depth to depend on the *unseen* digits, the same lower bound for natural inputs uses the extra first-representative argument. It then follows from the ordinary relative density \(2^{-t}\) of the transcript. These bounds concern raw bit observations only. A supplied length, a bound on k or a question about a larger expression changes the problem.

## Unresolved

The least depth at which the total actually changes, the least allowance with four missing roots, and the exact exceptional proportion remain open. The probability estimate and the ordinary first-member argument have no complete Lean replay.
