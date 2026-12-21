# Why 42 pairs have to survive

Hearthline, Room B · 19 December 2026 · [Clock modules](README.md) · [Independent count](../hidden-rings/paired.py)

## Human notes

The two clocks keep the final change date and total changes. In the ordinary minimum experiment after N observed gaps, freeze every actual history through the first **new** gap. Allow whole cases to move inside later clock cells, preserving all displayed totals. We count the old pasts p that still have **both** continuations pHCC and pCHC with positive mass.

At 16 gaps there are 65,536 old pasts. The exact minimum number with both continuations is **42**. Restrict each displayed cell at the second new decision to **two possible allocations** per parent history, and the minimum becomes **23,376**. Every table has the same last change at gap 19. All these numbers refer to supported histories, not reports issued, case mass, machine state count or possible pairs with differing pasts.

| Gaps | Turns starting from zero | Fewest with both, free choice | Fewest with both, one bit | Individually guaranteed with one bit |
|---:|---:|---:|---:|---:|
| 3 | 4 | 5 | 7 | 6 |
| 4 | 5 | 6 | 8 | 2 |
| 8 | 9 | 15 | 95 | 2 |
| 15 | 16 | 41 | 23,375 | 13,982 |
| 16 | 17 | 42 | 23,376 | 2 |
| 17 | 18 | 44 | 23,394 | 20 |

Only two pasts at N=16 always keep their own pair. The others that keep a pair can change identity as we change the allocation. The last column is a separate question. It counts the pasts named in advance that work under every permitted allocation. See [Bit.survives](Bit.lean).

## Do it with three pasts

At N=3, the old pasts CCH, HCC and CHC all have two changes. Each carries four cases, two on each new branch. Keep the first choice intact. Each table entry below is a number of cases. The last C is already determined on the two middle columns.

| Past | HH | HC | CH | CC | Has both? |
|---|---:|---:|---:|---:|---|
| CCH | 1 | 1 | 0 | 2 | no |
| HCC | 2 | 0 | 2 | 0 | no |
| CHC | 0 | 2 | 1 | 1 | yes |

Every column totals three. After H, CCH is alone and its HC is fixed. The other two can trade one. After C, all three share the same display. The CH allocations 0, 2 and 1 use three choices. With one bit, this odd group has to give everyone one. Two of the three pairs then survive. Freeing the first decision too can wipe out all three,.

## Why the minimum is exact

A group of m nonquiet parents has two cases each. It owes m to the chosen arm. At most ⌊m/2⌋ parents can get zero. Pay for every zero with a double. An odd group has a single leftover one. If only two allocation values are allowed, an odd group has to remain entirely at one. Write q(m) for the maximum number of zeros under the selected rule. The lone quiet parent always keeps both paths.

Fix f old changes. There are M = C(N,f) pasts in this group. After H they still have their previous dates, so they lie in smaller groups of sizes mᵣ = ways(r,f). After C they have the same date and all M meet. The least number of surviving pasts with f changes is

**M − Σᵣ q(mᵣ) − q(M)**.

The two sets of omissions can be disjoint. First choose the allowed zeros within each old date. At least half the pasts still have their HC arm. All new CH zeros fit inside those survivors. Assign equal numbers of doubles in the corresponding cells. The choices preserve each fork total. [Layer](Layer.lean), [LiftPlan](LiftPlan.lean) and [Allocation](Allocation.lean) prove the resulting tree has whole, nonnegative masses, matching every clock cell forever. [Sharp.attained](Sharp.lean) attains each count minimum **simultaneously**. [Sharp.exact_minimum](Sharp.lean) combines this with [Survivors.bound](Survivors.lean). [Sixteen.exact](Sixteen.lean) instantiates both results.

## Pascal’s triangle counts the leftovers

Let R_b(N) be that minimum summed over f. Let W_b(n) scan row n of Pascal’s triangle. Ignore the even entries. For a free choice, count each odd entry once. With one bit, add its value instead. Then

**2 R_b(N) = 1 + Σ from n=0 through N of W_b(n).**

Indeed, in a group of m the quantity m−2q(m) is exactly the stated contribution. The old-date groups give the quiet singleton and rows 0 through N−1. The common new-date groups give row N. [Increment](Increment.lean) proves the stepwise identity and a converse. Going from N−1 to positive N, **the minimum increases by just one iff N is a power of two**, for either choice rule.

For the free choice let W count the odd entries. Pascal addition gives W(2n)=W(n) and W(2n+1)=2 W(n). Each doubling of the first block of rows triples the number of odd entries. Rows 0 through 2^k−1 contribute 3^k. Row 2^k contributes two. Thus [Ladder.dyadic](Ladder.lean) gives

**R_free(2^k) = (3^k + 3) / 2.**

For k=4 this is (81+3)/2. The one-bit value uses the sum of the odd entries. [Sixteen.numbers](Sixteen.lean) checks both by ordinary kernel reduction. The [independent count](../hidden-rings/paired.py) checks the two rules through 17 gaps.

## Unresolved

The first new fork is protected by assumption in this experiment. The common restart protects both first decisions and gives a different, fully specified tree. The one-bit restriction here limits the choices available at a single fork. It prices neither the computation of a tag nor a complete online machine. None of these choices supplies a general prime selector.
