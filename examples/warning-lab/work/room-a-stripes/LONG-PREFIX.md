# Beyond the first interval

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Explore the two intervals](outer.html) · [Earlier width](STRIDE.md) · [Separate square test](OUTER-SQUARE.md) · [Proof map](MAP.md) · [Evidence](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#beyond-the-first-interval).

**Append at least 28 zeros in binary.** For \(m\ge28\) set
\[
 p=\lfloor\log_2 m\rfloor,\qquad c=2^p,\qquad B=2^{m-p}.
\]
At every positive multiplier \(t\le B\), the two consecutive allowances \(2^m t\) and \(2^m t+1\) both have their full root counts. At allowance k this means exactly k distinct roots in the 2-adic integers of \(k!\sum_{j=0}^k\binom Xj\).

[Stripes.Expansion.twins](LongPrefix.lean) proves this for every such m and t. The last endpoint is included. Since \(c\le m<2c\), the value B lies between \(2^m/m\) and \(2\cdot 2^m/m\). At \(m=91\) the earlier result reached \(2^{63}\) multipliers. This reaches \(2^{85}\).

## Which multipliers in the next interval could fail?

Take \(t=B+u\) with \(1\le u\le B\). If either allowance loses any roots, [second](NearbyLoss.lean) requires **all** of
\[
  c+p\le m,\qquad u\text{ odd},\qquad
  (2^c-c-1)u < (c+1)B .
\]
The parity follows from the theorem for t because B is even. Thus if \(c+p>m\), every multiplier through \(2B\) works. This includes all m that are powers of two from 32 on. At other widths only the odd offsets through \(\left\lfloor((c+1)B-1)/(2^c-c-1)\right\rfloor\) can qualify. These tests only exclude losses. The remaining offsets require more work.

| Zeros m | First B multipliers guaranteed | Next B multipliers still open under these conditions |
| ---: | ---: | ---: |
| 28 | 16,777,216 | 2,177 |
| 32 | 134,217,728 | 0 |
| 36 | 2,147,483,648 | 0 |
| 37 | 4,294,967,296 | 17 |
| 64 | \(2^{58}\) | 0 |
| 91 | \(2^{85}\) | 68,157,440 |
| 128 | \(2^{121}\) | 0 |

At 91 the conditional remainder is less than one in \(2^{58}\) of the second interval. The [square calculation](OUTER-SQUARE.md) goes further for 28 through 511 using a written reduction and finite arithmetic. That stronger coverage is outside the Lean statement.

## The proof

### 1. Two bits of precision per level

Write \(b\in\{0,1\}, N=2^mt,\ k=b+N,\ g=p+3\). At the original b the cleared polynomial is 1 or \(X+1\). Substituting \(a+2^d X\) costs at most d powers of two in its common coefficient factor. Appending the zero-weight samples to reach the new degree increases the content by at most the cost of those factors. The weight changes preserve the resulting relative index if \(2d<m\). This replaces the earlier triangular cost in this case.

[EarlyDigits](EarlyDigits.lean) transfers the old losses through level \(g+3\) and leaves every later change needing a new seed at an address \(a\ge2^{g+1}\). Here a seed is a split with relative index two and left index zero. The width inequalities follow from \(4g\le m\), starting at 28 and also holding at every power of two thereafter. See [covers](LongPrefix.lean).

### 2. The two costs share digits

For a candidate a the [moment test](SEEDS.md) forces a high reading of
\[
 M_k(a)=\sum_{j=0}^{J}\frac{w_j(k)}{a-j},\quad
 w_j(k)=(-2)^j\binom{k}{j},\qquad J=2m+R ,
\]
where \(k<2^R,\ R\le2m\). Its required order is at least \(2m\). All potential poles lie below \(2^g\). A candidate away from them would require a root near the old polynomial. At b = 0 that is impossible. At b = 1 the first pass puts a near −1. Now \(v_2(a-j)=v_2(j+1)\) throughout this sum. The j-th weight change pays that much already. [RemoveBoth](RemoveBoth.lean) upgrades the closeness to m digits and then uses the [signed slope test](NegativeExclusion.lean) to exclude it.

Suppose instead that a is close to some sample i. The older argument forces \(b<i\le J\). Write
\[
 S=S_b(i)\in\{1,i+1\},\quad v=v_2(S),\quad D=i\binom{i-1}b .
\]
[ExactDistance](ExactDistance.lean) keeps the actual order v and proves \(2^{m+i-v}\mid a-i\), with \(v\le i\). At another sample j set \(q_j=v_2(i-j)=v_2(a-j)\). For \(i<2^{p+1}\),
\[
 q_j+v+\lfloor\log_2 j\rfloor\le j+p+b.
\]
Use zero for the logarithm at j = 0. The essential point when \(b=1\) is \(2^{\min(v,q_j)}\mid j+1\). When \(j\le b\), the terms with two denominators also satisfy \(2(q_j+v)\le i+j+p+b\). [PairedDenominators](PairedDenominators.lean) proves both. Since \(2^b\mid D\), these inequalities bound the effect of *all* other terms in the scaled sum. [RepricedTerms](RepricedTerms.lean) handles weight and denominator changes separately.

### 3. Translate back to ordinary size

The [last signed digit](LastWeightBit.lean) gives the same precision for sample i. Putting it back in the short reading forces
\[
         S(a-i)\equiv 2^i N\pmod {2^{\,2m+i-p}}.                 \tag{1}
\]
The same calculation works with any \(p'\ge1\) below m such that \(i<2^{p'+1}\), giving that exponent with \(p'\) in place of p.

In the first interval \(N\le2^{2m-p}\). The lower bound on \(a-i\), together with \(a-i<N\), implies \(i<2^{p+1}\). The two sides of (1) now satisfy
\[
           0<S(a-i)<2^i N\le2^{\,2m+i-p}.
\]
They cannot be congruent. [IndexRoom](IndexRoom.lean) includes equality at the upper endpoint.

### 4. What survives farther out

More generally choose \(2\le q\le p\) and \(t\le2^{m-q+1}\). Then \(i-v\le m-q\). If i reaches any \(2^r\), \(r\ge2\), discounting v cannot take i below that value. For b = 1, this follows from divisibility of \(i+1\) by \(2^v\). In particular \(i<2^{p+1}\). And \(i<2^q\) would give the previous contradiction using \(p'=q-1\). Thus \(2^q\le i\) and \(2^q+q\le m\).

Dividing the positive difference in (1) by its modulus gives positive integers z and u with
\[
  t=Bz+u,\qquad S(a-i)=2^{m+i}u,\qquad
  2^{2^q} u < (2^q+1)t.                                     \tag{2}
\]
The last inequality uses \(S\le i+1\) and that \((i+1)/2^i\) decreases with i. [ThresholdBits](ThresholdBits.lean) derives the division, and [NarrowSliver](NarrowSliver.lean) proves the location test. When \(q=p\), only z = 1 fits. Even t already work by moving a factor of two into m. This is the second-interval result.

For \(q=\lceil\log_2(2p)\rceil\), consider \(1\le t\le T=2^{m-q+1}\). Now \(2^m/(2p)<T\le2^m/p\). [SliverCount](SliverCount.lean) bounds the possible exceptions by
\[
 (2^{p-q+1}-1)(2^{m+2-2^q}-1).
\]
These are upper bounds on the number of positive quotient and remainder choices in (2). [LargeNeighbourhood](LargeNeighbourhood.lean) gives the simpler exceptional fraction bound \(8/m\) and proves that the successful proportion tends to one.

## Unresolved

It remains open here whether every second interval works at all widths. The odd-offset region marks the limit of a necessary test. No first failure is claimed. The main room owns the separate question of actual hits.
