# How much can all the exceptional shifts cost?

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [When a missing pair moves](pairs.html) · [Previous recurrence](COPIES.md) · [Map and commands](MAP.md) · [Checks](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#pair-budget).

**A fixed starting allowance has a finite budget for the total number of extra pairs across a growing family of shifts.** Every shift in the family eventually preserves the parity of the deficit. Some can still change its size.

For each nonnegative integer b write
\[
 F_b(X)=b!\sum_{i=0}^b\binom Xi,\quad
 R_b=\#\{\text{distinct roots of }F_b\text{ in }\mathbb Z_2\},
 \quad h(b)=b-R_b,\quad U_b=R_b-(b\bmod2).
\]
When b is odd, one of the roots is −1. The proof excludes this root from the count \(U_b\). At b = 0 both counts are zero.

For **every fixed b and all sufficiently large m**, put \(T=2^{\lfloor m/3\rfloor}\). For every integer t from 1 through T there is a nonnegative integer \(p_t\) with
\[
 \boxed{h(b+2^m t)=h(b)+2p_t,\qquad p_t\le U_b,\qquad
        \sum_{t=1}^{T}p_t\le (3b-1)U_b.}
\]
The sum is over one fixed m at a time. The right side at b = 0 is zero. [Stripes.Mass.total](TotalCopies.lean) proves this. The finite version [range_charge](TotalCopies.lean) works when the [previous sufficient width check](SlideRange.lean) passes. It needs no larger starting width.

The earlier [count of exceptions](COPIES.md) charged each changed t once. Now a change by six costs three units, even if it occurs at a single t. For a fixed b the entire sum is bounded independently of the number T of inputs tested. The bound permits zero exceptions. Its size and the sufficient starting width can both be very large.

## Two full neighbours

For b = 0 and b = 1 there is no available root after the exclusion. [consecutive_full](ParityCopies.lean) therefore proves that, once m is sufficiently large, every pair
\[
                     2^m t,\qquad 2^m t+1
\]
has all its roots at both positions, simultaneously for \(1\le t\le T\). In particular the fixed patterns at 0 and 1 cannot fail at infinitely many power-of-two exponents.

The upper limit on t matters. Even after fixing any number of trailing zeros, [larger multipliers can lose arbitrarily many pairs](Unbounded.lean). Try **Outside the range**. For \(m=5,\ b=1\), the finite table gives two full examples at 33 and 65. Keeping the same five low bits and taking \(t=6\,388\,326\,546\,681\,131\,043\) gives a loss at address 130, depth 72. That test certifies a local loss only. None of these small exponents is assumed to pass the sufficient large-m check.

## Why the total has a bound

### 1. Get past the old losses

The [shift proof](SLIDE-PROOF.md) fixes comparison depth D, cutoff g and width \(W=m+\lfloor m/3\rfloor+1\) with \(k=b+2^m t<2^W\). By depth D, all the original losses have already happened in the new tree. At that level the relative index is at most two everywhere and at most one below address \(2^g\).

Before any new seed, the adjusted order can increase by at most three per level. A seed is an index-two parent whose left child has index zero. If it happened at \(a\ge2^g\) before W, the zero child would need adjusted order \(v_2(k!)+a\). It can have at most \(v_2(k!)+D(D+1)/2+3W\). The parameters give
\[
                     D(D+1)/2+3W<2^g.
\]
So the cap survives to W without any new loss. All disks at W now contain at most one of the sample integers \(0,\ldots,k\). Their actual local degrees are at most two. Local degrees never increase along a branch. [NoEarlyPairs](NoEarlyPairs.lean) proves these steps.

### 2. Give every possible pair an address

A drop of one is impossible for these polynomials. Hence from W on every drop is zero or two. The integer \(p_t\) is exactly half of the added deficit. The earlier [flow inequality](FlowTotal.lean) starts with zero outstanding contribution at W. It bounds \(p_t\) by the number of distinct addresses \(a\ge2^g\) at which the index is at least two and the left child drops to zero. Each such address must be a sample, so its index is exactly two. [PairCharge](PairCharge.lean) makes this an upper bound by seed addresses. A transfer can preserve the pair, so equality with the number of seeds is unnecessary.

### 3. Each old root can be used only once per t

Each of these addresses supplies a high reading in the [short polynomial test](SlideSeed.lean). The [sample obstruction](ClearSamples.lean) rules out proximity to every small integer pole. The remaining reading forces \(F_b(a)\) to have high order. At the old resultant horizon \(q\), the address \(a\bmod 2^q\) must be in an occupied disk. Every occupied disk there contains exactly one old root. [OldSlots](OldSlots.lean) gives the count \(R_b\). If b is odd, an address agreeing with −1 through the horizon would agree much farther, contradicting the [nonzero signed sum](NegativeExclusion.lean). That removes exactly one disk.

Suppose two addresses a and y for **the same multiplier** land in the same original disk. The [first-order relation](ShiftLaw.lean) for both readings at the same reference y has the same multiplier term. Subtracting cancels it. The remaining quantity \(F'_b(y)(a-y)\) is divisible by at least \(2^u\), where \(u=2m-6e\) in the previous proof. The derivative order is less than q, and \(q+W\le u\). Hence \(2^W\mid a-y\). Both addresses lie between zero and k, strictly below \(2^W\), so they coincide. [DistinctAddress](DistinctAddress.lean) proves the exclusion and the injection. This gives the per-input cap \(p_t\le U_b\).

### 4. Now sum over t

For a fixed eligible disk, choose one address at every multiplier that uses it. All those samples are in the same old group. The [line argument](ShiftGroups.lean) gives fewer than \(3b\) distinct multipliers when b is positive. Counting by disks instead of by multipliers gives at most \((3b-1)U_b\) pairs altogether. [CopyCost](CopyCost.lean) and [TotalCopies](TotalCopies.lean) check both directions of this count. No independence of the shifts is assumed.

## What survives at powers of two?

* [block_parity](ParityCopies.lean) holds for every sufficiently late exponent and every allowed multiplier simultaneously at any fixed finite list of starts. It preserves the original parities, whatever they are. A first odd deficit, if one exists, cannot have a smaller base meeting these bounds.
* [sites_density](SameLosses.lean) upgrades the written observation from the [previous result](COPIES.md). At a density-one set of exponents, any fixed finite collection of original allowances repeats every split loss at its exact address and depth. The original horizons suffice once all their low digits agree. Equality of totals then leaves no possible later drop.
* [error_log and mean_error](CopyError.lean) bound the sum of absolute errors over the first N exponents by a constant plus \(6(3b-1)U_b\,\mathrm{bits}(N)\), with zero coefficient at b = 0. Indeed, in any sufficiently late interval of exponents from m through \(m+\lfloor m/3\rfloor\), take the multipliers that are powers of two and apply the pair bound. Three such intervals cover a doubling. In particular the mean absolute change in the deficit tends to zero.

## Finite controls

The [interactive comparison](pairs.html) covers ten starts and \(m=1,\ldots,14\), with every positive t through \(2^{\lfloor m/3\rfloor}\). These are 920 comparisons. Some lead to the same allowance. Among them 111 increased the deficit, 47 decreased it, 44 preserved the amount with a change of location or depth, and 718 preserved all losses.

At \(b=78,\ m=12\) there are 16 displayed multipliers. For the four checked groups of four, the first choice moves the loss from 138 at depth 10 to 1,162 at depth 11. The next choice preserves it. The third has all its roots and the fourth preserves the original loss. The early decreases illustrate why the theorem requires an initial width check. This cycle is finite evidence.

## Unresolved

Beyond 0 and 1 it remains open here whether a fixed b can fail at infinitely many exponents. The bound does not decide universal parity, an optimal starting width, or whether the maximum number of simultaneous new pairs can occur. The [main room](../claim-window-crossover/README.md) studies actual hits separately.
