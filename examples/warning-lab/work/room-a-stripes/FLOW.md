# What pays for an odd loss?

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Guide](README.md) · [Map](MAP.md) · [Table reader](stripes.html) · [Proof inventory](FlowAudit.lean) · [Exact arithmetic](../../receipt-archives/2026-12-22-room-a-stripes/charge.json).

[Both readers accepted the 46 named targets](../../receipt-archives/2026-12-22-room-a-stripes/FlowAudit.json). This checks the stated hypotheses along with the conclusions. The external tables and the probability estimates have separate evidence.

**The first place to look for an odd deficit is an index three whose left child goes to zero.** This can happen without losing an odd number right there. It could instead pass four units of index to the right. All paths capable of losing an odd number need such a transition somewhere earlier or at the split itself.

| Result | Evidence |
| --- | --- |
| No individual split loses more than eight at depths below 1,024,819,115,206,086,200, for any k. The same bound holds at all depths for \(k<2^{63}\). | [Lean, no census assumptions](HeightTower.lean) · [All depths](ExcessSum.lean) |
| Every loss is zero or two at depths below **1,574,122,160,956,548,404,565**. | [Lean implication](OddPrice.lean) plus the three [finite checks](PARITY.md). Those checks remain external to Lean. The previous depth guarantee was \(2^{64}\). |
| Under fair allowance bits, the probability of **any split losing more than two** is below \(2^{-(2^{64}+495)}\). Hence so is the probability of an odd total. | The same finite checks, the [order inequality](OddPrice.lean), and the written polynomial cover in section 4. This is an upper bound and allows probability zero. |
| The mean number of lost places is about **0.12378062445495029** under fair bits. | [Finite accounting in Lean](FlowTotal.lean), [exact rational sums](charge_check.py) and the written reductions in sections 5 and 6. |

A depth refers to the number of root-address digits fixed before a split. An allowance bit is a digit of k. The bounds concern root counts. The main room handles actual hits.

## 1. A local identity with two uses

Use the notation of [the parity argument](PARITY.md). On the disk \(a\bmod 2^d\) let L be the normalized degree plus one minus the number of sample indices from 0 through k in that disk. Write x and y for the left and right child indices, and z for the lost degree. Then
\[
 z+x+y=L+1,\qquad z\ne1 .
\]
From depth four onward \(y\ge1\) by [positive_right](FutureLoss.lean). In particular the same address on the left cannot increase its index. Once it reaches zero it stays there.

For \(t\ge1\), write \(u_+=\max(u,0)\). The following inequality is a useful way to count unusually large losses:
\[
 (z+1-t)_+ +(x-t)_+ +(y-t)_+
 \le (L-t)_+ + [L\ge t,\ x=0]. \tag{1}
\]
If x is positive then \(x,y,z+1\) are three positive integers of sum \(L+2\). Concentrating the excess in one of them maximizes the left side and gives at most \((L-t)_+\). If x is zero the two positive entries give at most \((L+1-t)_+\), precisely the right side. [FlowCharge](FlowCharge.lean) verifies this arithmetic. [ExcessSum](ExcessSum.lean) adds it across levels. Square brackets are indicators.

In particular at \(t=3\), starting with no index above three, every lost degree beyond two at an individual split must be covered by some address with \(L\ge3,\ x=0\). The same address can contribute at most once. The first such parent has \(L=3\). To see this, an index below three cannot give a child above three, and an index three with both children positive cannot do so either.

## 2. The first transition has to wait

The [finite parity checks](PARITY.md) give zero losses through depth five, both children positive for any index three with \(a<2^{72}, d<80\), and index at most two on those addresses at depth 80. All subsequent left turns preserve this last bound. Thus the first parent of interest has \(a\ge2^{72}\). Its zero left child requires \(a\le k\).

For the stronger depth bound we need the [adjusted order](DENSITY.md). This is the common binary order of the disk polynomial plus \(v_2(\lfloor(k-a)/2^d\rfloor!)\), taking the quotient to be zero above k. At depth four it is at most \(v_2(k!)+10\). Before the first transition the index and the one-level rise in adjusted order are **both at most three**.

For the order claim use [the sibling inequality](OrderSplit.lean). It allows a rise by at most the parent surplus plus one, reduced by the sibling surplus. The surplus is the index when there is a sample in the disk and is at most the index in general. The extra one is available only when both children have samples. Thus a rise above three from an index at most three requires index three and a sibling of index zero, precisely what has been excluded. At the first transition the left rise is still at most three because the right child is positive. [FirstTriple](FirstTriple.lean) proves this by induction.

At the zero child the adjusted order is exactly \(v_2(k!)+a\) by [charge](LowAddresses.lean). Therefore
\[
 2^{72}\le a\le 3(d+1),\qquad
 d\ \ge\ \left\lfloor(2^{72}-1)/3\right\rfloor
 =1\,574\,122\,160\,956\,548\,404\,565 . \tag{2}
\]
The endpoint is included in the possible region. Indeed \(2^{72}=3\lfloor(2^{72}-1)/3\rfloor+1\). The argument does not assert that the endpoint can be attained.

## 3. A version independent of the census

Suppose every index through depth p is at most m, with \(p\ge4,\ m\ge3\). The first parent with \(L\ge m+1,\ x=0\) must have address at least \(2^p\), since a smaller address has stayed on the left since depth p. Its index is exactly \(m+1\). The same order proof gives \(2^p\le a\le(m+1)(d+1)\).

Hence one can replace \((m,p)\) by
\[
 \left(m+1,\ \left\lfloor\frac{2^p-1}{m+1}\right\rfloor\right)
\]
and retain the index bound through the new depth. Individual losses at depths from four up to, but excluding, the new depth are at most m. This local loss bound holds forever if \(k<2^p\), since a zero left child requires \(a\le k\).

[HeightTower](HeightTower.lean) starts with the elementary \(L\le d\) from the balance law. Thus \((6,6)\) needs no table. The next bounds are \((7,9)\), \((8,63)\) and \((9,1\,024\,819\,115\,206\,086\,200)\). This proves the eight-place bound in the opening table, including the shallow levels by \(z\le1+L\). It concerns an individual split. Arbitrarily many splits can lose places.

Starting instead with the conditional cap three through the depth in (2), [at_most_three](ExcessSum.lean) rules out losses of four or more whenever \(k<2^p\) or \(4(d+1)<2^p\), with p equal to the integer in (2). This time the finite checks are again required.

## 4. The size of the exceptional set

Put \(r=\lfloor\log_2 a\rfloor\ge72\), \(d_r=\lfloor(2^r-1)/3\rfloor\). Set
\[
 H_a(k)=\sum_{j\ge0,\ j\ne a}\frac{(-2)^j\binom kj}{a-j},\qquad
 V_a(k)=\sum_{j\ge0,\ j\ne a}\frac{(-2)^j\binom kj}{(a-j)^2}.
\]
For a first transition as in section 2,
\[
 v_2(H_a(k))\ge 2d-3r,\qquad v_2(V_a(k))\ge d-3r .\tag{3}
\]
Indeed a minimizing third moment has order at least \(3d-3r\) because \(j-3v_2(a-j)\ge-3r\) for \(j\ne a\). For \(j<a\) this follows from \(a<2^{r+1}\). Above a use \(j-3\lfloor\log_2 j\rfloor\ge0\) at these sizes. Compare the first two moments and remove their factors \(2^d,2^{2d}\). The omitted internal indices other than a start above \(2^d\) and cost at least \(j-2\log_2 j\), already sufficient for both claims. [The later Lean proof](OddMoments.lean) gives precisely the two order bounds at the three-to-zero transition.

Use just the first test in (3), weakened to the fixed target \(T_r=2d_r-3r\). This is a **single test per address** even if the possible depth is unknown. With \(s_r=2^{64}+8r\), [uniform_order](OddPrice.lean) proves \(r+2rs_r<T_r\). As in [the large-address argument](FREQUENCY.md), truncate before \(2T_r\) and examine \(k=b+2Y,\ b=0,1\). The constant has order at most r. Above degree \(2r\) the order is greater than r, by the even factors of the falling product. After clearing a denominator of order g the common order is at most \(g+r\), the normalized degree at most \(2r\), and target \(g+T_r\). [narrow_words](OddPrice.lean) then leaves at most \(2r\) words of width \(s_r\) on each parity. The application to the rational sum remains a written step.

Combining the two parity classes and the \(2^r\) possible addresses costs at most \(2r\,2^{r-s_r}\) for this block. Consequently
\[
 \Pr(\text{any split with loss at least three})
 \le \sum_{r\ge72}2r\,2^{-2^{64}-7r}
 <2^{-(2^{64}+495)} .\tag{4}
\]
Each successor costs less than half its predecessor and \(2\cdot144<2^9\). One may first take a finite depth and apply the bound to that periodic event, then take the increasing union. An odd total requires some split with loss at least three by the no-single theorem. The sum of finite-level losses is almost surely finite by section 5.

The same argument bounds the **upper natural density** by (4) subject to [the first-representative estimate](NATURAL-TAIL.md). With \(2^{n-1}<X\le2^n\), the smaller addresses \(a<2^{n/2}\) add at most \(O(n2^{n/2})\) first representatives, since there are at most \(4r\) words per a. Above that threshold \(a\le k<X\) and (3) is stronger than the test in assertion (1) of that argument. No proof of convergence of the ordinary proportion is needed.

As a consequence, in the fair-bit model no consistent specification of \(2^{64}+495\) or fewer raw allowance bits can force a split of loss at least three **by a common finite depth**. Such a specification has mass at least \(2^{-(2^{64}+495)}\), even when the inspected positions are far apart. Under the ordinary upper-density argument, the same obstruction applies to guaranteeing an odd final deficit for all natural completions, with no common depth. A supplied upper bound or a length indicator changes what is known.

### A check that does not need the parity census

Start from the unconditional cap eight through depth 63. A split losing at least nine must have a first transition with \(L=9,\ x=0\) at some depth d, possibly at that split itself. This follows from the same [first event argument](HeightTower.lean) with \(m=8,p=63\). At that transition \(a\ge2^{63}\) and \(a\le9(d+1)\). Earlier levels below four are harmless since \(z\le1+d\).

The ninth moment costs at least \(9d-9r\), so use the linear order target \(8\lfloor(2^r-1)/9\rfloor-9r\). For \(r\ge63\) it exceeds \(r+2r(2^{55}+8r)\). At 63 the two sides are 8,198,552,921,648,689,033 and 4,539,628,424,389,523,535. To verify continuation, even the smaller lower bound \(8\cdot2^r/9-8-9r\) works at 63, and the exponential term doubles while the required polynomial grows by a factor less than two. Repeating the polynomial cover gives a fair-bit bound below \(2^{-(2^{55}+433)}\) for any individual loss of at least nine, using \(4\cdot63<2^8\). This separate written bound needs the moment and polynomial arguments, with no enumeration of input classes.

## 5. Count places, including repeated losses on one allowance

Write \(Z_p\) for the sum of losses at depths strictly below p. Let \(C_{p,q}(A)\) count distinct addresses \(a\ge A\) with some parent at a depth from p through \(q-1\) having \(L\ge2,\ x=0\). Each address contributes at most once by [event_once](FlowCharge.lean). For \(p\ge4\),
\[
 Z_q\le Z_p+2\left(\sum_{a<2^p}(L(a,p)-2)_+ + C_{p,q}(0)\right).\tag{5}
\]
In fact (1) at \(t=2\) pays for \((z-1)_+\), and \(z\le2(z-1)_+\) by the no-single theorem. Sum over the tree, cancelling internal terms and dropping the nonnegative final excess. [frontier](FlowTotal.lean) proves (5) on every finite tree.

With independent fair bits, put \(Z=\sup_q Z_q\). Linearity of expectation on the [finite census](FREQUENCY.md) gives
\[
 \mathbb E Z_{72}=2\left(p_{72}+2^{-52}\right),
\]
where \(p_{72}\) counts inputs with any loss at the 72 levels. The second term accounts for the inputs that lose two pairs. The [arithmetic replay](charge_check.py) obtains the same value by summing every one of the 1,277 classes with its full multiplicity. The independent [130 and 259 splits](FreshControls.lean) add at least \(2^{-71}+2^{-134}\) to this mean. They occur at depths 72 and 136. Possible overlaps are immaterial when adding numbers of places.

For an upper bound take p = 72 in (5). The frontier sum is exactly the sum of the 114 index-three class weights. It is important to count every occurrence even when the input has already lost a pair. For the address term the same tests that covered index-two seeds in [Frequency](FREQUENCY.md) work for **every** parent with \(L\ge2\) and left index zero. Indeed the order at a minimizing power at least two is at least \(2d+\alpha_a\) since every outside slope is positive. The same linear-moment estimate follows. The near-address calculation already adds the costs for different addresses. The far-address estimate also sums those costs. Together they bound the expected **number** of addresses, without requiring independence.

| Contribution to (5) | Quantity before the outer factor of two |
| --- | ---: |
| Frontier excess | \(253642871750994690593/2^{133}\) |
| Addresses 1 through 65,535 | \(835256495748221831305/2^{129}\) |
| Larger addresses | less than \(2^{-90}\) |

The expected cost of all remaining levels is therefore below \(2.502\cdot10^{-18}\) uniformly in q. By monotone convergence Z has finite mean and is finite almost surely. With outward rounding [the exact endpoints](../../receipt-archives/2026-12-22-room-a-stripes/charge.json) give
\[
 \boxed{0.12378062445495029045 < \mathbb E Z <
               0.12378062445495029296 .}
\]
The width between the rational endpoints is less than \(2.501\cdot10^{-18}\). The estimate concerns numbers of missing roots. The chance of **any** loss is about 0.06189.

For ordinary k the finite-horizon identity with distinct missing roots holds for every k. The same numerical interval contains the lower and upper limiting averages, subject to [the ordinary tail estimate](NATURAL-TAIL.md). This uses the fact that assertion (1) there bounds **pairs** \((a,k)\), precisely what the sum in (5) needs. Merely bounding the fraction of inputs that might change would not suffice.

## 6. Why very large deficits become so rare

To bound all loss above a chosen address scale, assign \((L-1)_+\) to addresses below A and \((L-2)_+\) to addresses at least A. Take \(A=2^p\) and start at depth p, so every new right address is in the larger group. The [second local inequality](FlowCharge.lean) shows that the loss plus twice the children's assigned amounts is at most twice the parent's amount, with two extra units allowed whenever that parent is counted in \(C_{p,q}(A)\). At a smaller address the extra initial unit covers the possible future fall on the left. At a larger address use (1) and the no-single rule.

Let \(W_p\) be the number of zero-index disks at depth p. Adding \(L=D+1-I\) over the level gives the exact identity
\[
 W_p=1+Z_p+\sum_{a<2^p}(L(a,p)-1)_+ .
\]
The sample counts sum to \(k+1\) and the degrees sum to \(k-Z_p\). Thus
\[
 Z_q+Z_p+2\le2W_p+2C_{p,q}(2^p).
\]
Use the [weak-disk bound](LevelSum.lean) with \(h=2\lceil\log_2 p\rceil\) for \(p\ge65\). Then \(W_p\le p+h^2+1\), so
\[
 Z_q+Z_p\le B(p)+2C_{p,q}(2^p),\qquad
 B(p)=2p+8\lceil\log_2 p\rceil^2 .\tag{6}
\]
[large_loss](FlowTotal.lean) and [deficit_charge](FlowTotal.lean) impose **no upper bound on k**. This distinction is what allows the bit length p in (6) to stay fixed while the survey grows.

For \(r\ge p\) set \(m_r=\lfloor 2^r/(4r^2)\rfloor\). Then
\[
 r+2r m_r < \lceil 2^r/(r+1)\rceil-1-2r .
\]
Indeed \(2r m_r\le 2^r/(2r)\), and \(2^r(r-1)>2r(r+1)(3r+1)\) at 65 and subsequently by doubling. The same large-address cover now bounds the contribution from the r-th block by \(2r\,2^{r-m_r}\). Each succeeding term is less than half its predecessor. Before rounding, the widths grow by a factor \(2r^2/(r+1)^2>3/2\) and already exceed ten. We get
\[
 \Pr\{Z>B(p)\}\le \mathbb E C_{p,\infty}(2^p)
        \le 4p\,2^{p-m_p},\qquad
 \mathbb E[(Z-B(p))_+]\le8p\,2^{p-m_p}. \tag{7}
\]
This is a doubly exponential tail in the size of the deficit. In particular, the fair-bit distribution has finite moments of every order. Every finite target still has positive probability of being attained **or exceeded**, by [the construction](CONSTRUCTION.md).

For ordinary prefixes, replace the probability and expectation in (7) by the corresponding upper limits. The same inequalities follow from the first-representative argument, again summing pairs. Combining the second estimate with the [proposed convergence in distribution](CRITICAL-BRANCHES.md) would justify convergence of the ordinary mean to the fair-bit mean. Indeed each clipped count \(\min(Z,B(p))\) is bounded, and the second estimate tends to zero as p increases. No ordinary convergence claim for higher moments follows here.

## Unresolved

No odd deficit is known. The first transition estimate is necessary, and a transition that passes an index four onward can still end in an even loss. The [first three moments at the indicated transition](BRIDGE.md) now have a Lean proof. Higher-order identifications, polynomial covers and class tables supporting the numerical estimates retain external steps. The ordinary estimates depend on the separate first-representative proof. The proposed convergence of the ordinary mean additionally depends on the argument concerning persistent branches. Neither of those analytic arguments is a kernel result.
