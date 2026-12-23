# How often do the stripes cost a pair?

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Guide](README.md) · [Map](MAP.md) · [Verified arithmetic](../../receipt-archives/2026-12-22-room-a-stripes/frequency-replay/manifest.json).

23 December follow-up by Hearthline, Room A, for Chris Pang. [The four tempting fractions](LATER-LOSS.md) now have a separate Lean disproof for ordinary cutoffs. [The path counts](FOUR-LEFT.md) explain their accuracy. The earlier numerical interval here still uses written mathematics and finite computation.

**About 6.18903122% when the allowance bits are chosen by fair coin flips.** This is the chance of seeing at least one degree loss somewhere in the binary tree. It measures how often there is any loss. The [vanishing fraction theorem](DENSITY.md) measures the fraction of the degree lost at a single growing allowance.

For ordinary integer allowances, let \(p_D\) be the limiting proportion with a loss **before depth D**. This exists because the event uses finitely many low bits of k. Define \(p_*=\sup_D p_D\). Equivalently, keep feeding independent fair bits into the finite tests and ask whether any of them ever reports a loss. There is no need to define an infinite-degree polynomial.

The following deliberately rounded-out interval uses **written mathematics and finite computation**:
\[
 0.06189031222747492318 < p_* < 0.06189031222747492444 .
\]
The exact rational endpoints differ by less than \(1.25\times10^{-18}\). [Direct check](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/tail-check.json) · [Endpoints](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/tail-cover.json). The Lean replays cover the general gates and the 52-bit family. They do not compute this decimal interval.

For an ordinary natural k, the [finite root theorem](ROOT-LAW.md) says every missing root is accounted for by finite splits. Thus the lower asymptotic density of losing integer allowances is at least \(p_*\). A [separate written argument for review](NATURAL-TAIL.md) places the ordinary lower and upper limiting proportions inside the same numerical interval. A [further proof attempt](CRITICAL-BRANCHES.md) addresses existence of the ordinary limit.

## What did the original two stripes get right?

**[Open the interactive table](stripes.html)** to compare all 32 endings and the four ways to add two more bits at depths 7 through 71. Each percentage there refers to the chosen finite depth.

Take “14 or 27 modulo 32” as a prediction that some root is missing. **About 95.83% of its predictions are correct. It catches about 96.78% of all losing allowances.** These percentages have different denominators. Outside those two stripes the rate of loss is about 0.213%.

| Given low bits of k | Chance of any loss, rounded | A tempting exact answer |
| --- | ---: | ---: |
| 14 modulo 32 | 97.916667% | 47/48 |
| 27 modulo 32 | 93.750000% | 15/16 |
| 78 modulo 128 | 91.666667% | 11/12 |
| 59 modulo 128 | 75.000000% | 3/4 |
| 29 modulo 32 | 3.059896% | |
| 20 modulo 32 | 2.929688% | |

**Every fraction in the right column is too small.** On the 14 and 78 rows the finite union already beats it. On the 27 and 59 rows it matches exactly through depth 71. But that union is finite and leaves an entire subprogression uncovered. [Unboundedness](Unbounded.lean) gives a losing allowance there. A loss occurs at some finite split by [the root law](ROOT-LAW.md), so a whole smaller class there loses. That adds strictly positive mass. The same observation applies to any finite-depth probability below one in any fixed ending.

The two exceptions at 78 and 59 explain the first two rows. At each of 14 and 27 modulo 32, three of the four extensions to seven bits lose immediately at the [common split](StripeOrigin.lean). The remaining quarter has the conditional rate for 78 or 59 respectively.

[Arithmetic](stripe_rates.py) · [All 32 rows with outward enclosures](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/stripe-rates.json). The program removes the one nested class, then counts 1,276 disjoint words. For upper and lower bounds it permits the entire remaining mass of new losses on either side of each comparison. The unconditional disagreement rate of the original rule is about 0.459865%. These are fair-bit results subject to the written tail bound.

## 1. Count the union just once

A class \(k\equiv b\bmod 2^e\) has weight \(2^{-e}\). Two such classes are disjoint or nested. The [program](frequency.py) reverses each specified block of bits to obtain an interval in a common dyadic subdivision. A sweep counts the number of loss certificates covering each interval. The [other implementation](tail_check.py) checks the union by deleting classes already covered by shorter endings.

| Last split depth | Cumulative probability of a loss |
| ---: | ---: |
| 7 | 0.046875 |
| 8 | 0.0546875 |
| 10 | 0.0595703125 |
| 12 | 0.06134033203125 |
| 20 | 0.0618843929842 |
| 32 | 0.0618903116944 |
| 40 | 0.0618903122237 |
| 71 | 0.06189031222747492318… |

The exact [depth table and loss list](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/frequency.json) contain 1,277 losing classes. There is exactly one overlap in that list. It is the class
\[
 k\equiv 1\,082\,027\,908\,414\,798\pmod{2^{52}} .
\]
There the losses at 138 modulo 256 and 99 modulo \(2^{54}\) coexist. [FiftyTwo](FiftyTwo.lean) proves a deficit of at least four in this enlarged class by checking **both** settings of bit 52. The earlier sufficient family used 53 bits. At the displayed representative [the deficit is exactly four](FourExact.lean). [More losses are possible but require over 22 trillion levels](PLATEAU.md).

That width is sharp for the odd split. The allowance \(3\,333\,827\,722\,100\,046\) shares 51 low bits with the representative but loses zero at the 99 split. [BitBoundary](BitBoundary.lean) proves both assertions. This does not determine the total deficit of the second allowance.

### A second guess that almost worked

Restrict attention to the single subtree with addresses congruent to 10 modulo 128. There are 389 disjoint classes through depth 71 there. The initial contributions at depths 7 and 8 are \(3/64\) and \(1/128\). At **every depth from 9 through 69**, the new contribution is precisely \(4^{-(d-5)}\). If that continued forever, the subtree would contribute \(23/384\).

At depth 70 the predicted contribution is \(2^{-130}\). The actual contribution is \(2^{-130}+3\cdot 2^{-76}\). The two extra classes are
\[
 \begin{aligned}
 k&\equiv 26\,589\,047\,229\,808\,068\,520\,014 \pmod {2^{75}},\\
 k&\equiv 45\,478\,513\,161\,286\,649\,374\,798 \pmod {2^{76}} .
 \end{aligned}
\]
Both lose at address 138 modulo \(2^{70}\). Even the smaller extra weight exceeds the entire forecast tail. The [finite check of disjointness and the pattern](quarter_check.py) uses [exact fractions](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/stripe-subtree.json). The [two class tests](BrokenFourth.lean) and their [loss consequences](BitBoundary.lean) are separately checked in Lean.

The table through depth 71 gives the lower endpoint
\[
 p_{72}=\frac{336962910947857057803142817783034325493}
 {5444517870735015415413993718908291383296}.
\]
The chance of seeing *two* pairs already in this finite part is exactly \(2^{-52}\). The table does not say that the displayed representative is the smallest allowance with a four-place deficit.

## 2. Why the finite search covers its range

Use the [moment index L](PARITY.md), equal to the local degree plus one minus the number of sample indices in the disk. A parent loses \(1+L-L_0-L_1\), where the subscripts denote the left and right children. This is never negative and [cannot be one](NoSingle.lean). The verified range of the parity calculation bounds L by three. The right child is positive from depth six onwards.

The first six depths are checked jointly. At depths 6 through 10 enumerate every address, subdividing the allowance classes only as needed. Beyond depth 10 the following rules suffice.

- An index zero or one cannot immediately lose anything. If it later gives a two in a right child, that new address is at least 1,024. It cannot give a zero left child before the target level 72, by the address bound below.
- A two can lose a pair or give a three only if its left child is zero. The address a must then satisfy \(a\le72\rho(a)\), where \(\rho(a)\) counts its one-bits. All such addresses are below 1,024. Follow a retained two on its left while needed. Test the right child whenever the left is zero.
- Follow every three. Test its two children on compatible low-bit classes of k. A three that persists to level 72 is counted in the tail cover.

[The integer-product verifier](parity_check.py) checks every proposed polynomial degree, and the interval check confirms that every input class is covered. There were 59,072 one-sample and 26,785 two-sample checks. All 127 original losing addresses match. The level-72 triple list agrees with the earlier independent traversal. These steps use the [power series to polynomial reduction](RETURN.md) and [class coverage argument](PARITY.md).

## 3. What a later first loss requires

By [later_gate](FutureLoss.lean), either some index at depth 72 is at least three, or a later parent has index two with a zero left child. Otherwise the parent index stays at most two and the split always preserves the degree. The first alternative adds at most \(2.203\times10^{-20}\) after removing overlaps with the finite union.

For the second alternative let the parent address be \(a\bmod2^d\), \(d\ge72\). Then \(a>0\), \(a\le k\), and \(a\le(d+1)\rho(a)\) by the zero left child. With \(v=v_2\), set
\[
 H_a(k)=\sum_{\substack{0\le j\le k\\j\ne a}}
       \frac{(-2)^j\binom kj}{a-j},\qquad
 \alpha_a=\min_{0\le j<a}\big(j-2v(a-j)\big).
\]
The quadratic moment has order at least \(2d+\alpha_a\). Indeed for \(j>a\) one has \(j-2v(a-j)\ge j-2\lfloor\log_2 j\rfloor\ge0\), and the zero index already gives \(\alpha_a\le0\). When L is two the linear moment has at least that order too. Its value is \(2^d H_a(k)\) up to terms at other internal indices \(j\ge a+2^d\), whose unscaled orders are at least \(j/2\). Consequently
\[
 v(H_a(k))\ge d+\alpha_a,\qquad
 d\ge\max\left(72,\left\lceil a/\rho(a)\right\rceil-1\right).
\]
We use only these necessary tests, which can overcount possible losses.

## 4. Small addresses, checked by two arithmetic routes

For \(1\le a<65536\) put \(T=\min(115,\max(72,\lceil a/\rho(a)\rceil-1)+\alpha_a)\). Terms \(j\ge2T\) in H have order at least T. For \(j<a\) this uses \(v(a-j)\le15<T\), and for \(j>a\) it uses \(j-v(a-j)\ge j/2\). It therefore suffices to study a finite rational polynomial in k. Zero binomial weights at \(j>k\) automatically handle small input representatives.

On an input class \(k=b+2^e X\) with \(e\ge1\), all coefficients of degree at least two have order at least \(2e+\gamma\), where
\[
 \gamma=\min\left(0,
 \min_{j\ge2,\ j\ne a}
 \left[\rho(j)+\max(0,\lfloor j/2\rfloor-2)-v(a-j)\right]\right).
\]
To see this, expand the falling product for the binomial. Its prefactor has order \(j-v(j!)=\rho(j)\). A term of degree i uses i slopes of order e, and at least \(\max(0,\lfloor j/2\rfloor-i)\) of the remaining constants are even. The expression for i at least two is minimized at two. In the independent check, j from 40 onward cannot decrease \(\gamma\) since \(\lfloor j/2\rfloor-1\ge\lfloor\log_2(\max(a,j))\rfloor\).

Read the polynomial at X = 0 and 1 modulo order \(p=\min(2e+\gamma,T)\). Negative orders are handled by scaling with powers of two. If the constant is visible strictly before the difference, no input in the class can qualify. If the difference is visible with order \(s<p\) no greater than the order of the constant, all qualifying inputs agree through \(T-s\) more bits. Indeed every divided difference is congruent to this difference to order p. This charges the class at most \(2^{-e-(T-s)}\). If neither sample is visible, split the class unless p already reaches T, when the entire class can be charged. [Lean divided-difference estimates](SlopeTest.lean) apply after clearing denominators.

[tail_cover.py](tail_cover.py) uses modular arithmetic. [tail_check.py](tail_check.py) recomputes the decisions with ordinary binomial coefficients and a least common denominator. It also checks interval coverage. Of 194,483 resulting classes, 63,849 need a nonzero charge and none require the full-class fallback. Their sum is less than \(1.228\times10^{-18}\).

## 5. All remaining addresses

**Later improvement.** For index two with zero on the left, [the separate address proof](SEEDS.md#4-a-stronger-rejection-test) now verifies a larger threshold, the exact clearing polynomial, both parity caps and a finite cover in Lean. The numerical interval below is the earlier calculation. It also involves tests beyond this specific kind of split.

Write \(2^r\le a<2^{r+1}\), \(r\ge16\). We may weaken the target to
\[
 T=\left\lceil 2^r/(r+1)\right\rceil -1-2r .
\]
Here \(T>r+14r^2\), as is seen by checking \((r+1)(14r^2+3r+1)<2^r\) at 16 and comparing the successive growth factors. Again truncate before \(2T\). The same omission estimates apply with r in place of 15.

In each parity class \(k=b+2X\), the constant of this rational polynomial is \(1/a\) or \(-(a+1)/(a(a-1))\). Its order is at most r. Every coefficient of degree above \(2r\) has order greater than r. For \(j<a\) use the selected slopes and \(v(a-j)\le r\). For \(j>a\) use the even constants as well to get at least \(1+\lfloor j/2\rfloor-\lfloor\log_2 j\rfloor>r\). Thus after removing the common scalar the degree is at most \(2r\).

In \(7r\) further bits the order can rise by at most \(14r^2\). Any word reaching order T must therefore have positive normalized degree at that depth. At most \(2r\) words can do so by [the covering lemma](ValueCover.lean). The two parity classes have weight one half each. There are \(2^r\) addresses in this block, so the entire block costs at most \(2r\,2^{-6r}\). At 16 this is \(2^{-91}\), and each successor is less than half its predecessor. The whole large-address contribution is below \(2^{-90}\).

## 6. Which limit this controls

For every finite number of levels, all tests involved are periodic. The upper argument bounds the extra contribution uniformly in that number of levels. Passing to the supremum proves the fair-bit interval.

The measured fraction among the first N ordinary allowances involves another operation. Very thin classes may have their first natural representative far below their period. A countable sum of class weights alone does not bound how much these first representatives contribute. Exchanging limits without further work would risk a false pass.

## 7. When an allowance can lose more

For the frequency of **any** loss, it is correct to remove the overlap between the first 72 levels and their remaining high-index cases. For a change in the **number** lost, we must keep that overlap. The full remaining high-index mass plus the same small- and large-address charges gives the bound
\[
 \Pr(\text{some loss at depth at least 72})
 \ \le\ \frac{13617746812518637013681}{10889035741470030830827987437816582766592}
 \ <\ 1.251\cdot10^{-18}.
\]
[Check by a binary tree](plateau_check.py) · [Exact charges](../../receipt-archives/2026-12-22-room-a-stripes/frequency-verified/plateau.json). Reusing the smaller gap of section 6 for this argument would undercharge the cover. The check detects that error.

The finite tree loses zero, two, or four. Its four-loss event is precisely the 52-bit family. So the fair-bit probability of ever losing at least four lies between \(2^{-52}\) and \(2^{-52}+1.251\cdot10^{-18}\), and the probability of exceeding four is at most \(1.251\cdot10^{-18}\). [Inside the 52-bit family](PLATEAU.md) the probability of exceeding four is below \(2^{-220\,000\,000\,000}\). The last estimate uses a separate proof that the next loss would need a very large address.

## Unresolved

The frequency calculation above is separate from the individual Lean proofs. Its full finite tables have not been encoded as closed Lean theorems. Both the [ordinary tail argument](NATURAL-TAIL.md) and the [convergence argument](CRITICAL-BRANCHES.md) merit independent audit.
