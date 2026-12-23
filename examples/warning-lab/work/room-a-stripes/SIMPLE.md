# Distinct roots from the interpolation remainder

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Stripe handoff](RETURN.md) · [Map](MAP.md).

**[Interactive phase plot](phase.html)** · [Formal count](PhaseCount.lean) · [Transfer in characteristic zero](AlwaysSimple.lean) · [Finite binary rule](ROOT-LAW.md). Both proof readers accepted the [complex proof](../../receipt-archives/2026-12-22-room-a-stripes/ComplexAudit.json) and the [full transfer](../../receipt-archives/2026-12-22-room-a-stripes/PhaseAudit.json). Numerical coordinates play no role in either proof.

**Claim and proof in words.** For every natural k, the polynomial
\[
 F_k(z)=k!\sum_{j=0}^k\binom zj
\]
has k distinct complex roots. Hence it has no multiple root over any characteristic-zero field. In particular a binary root cannot be multiple. This page gives the argument independently of numerical evidence. Check the [map](MAP.md) for formal status.

## 1. A remainder whose angle stays in one half-plane

The case k = 0 is immediate. Take \(k\ge1\), \(\lambda=\log 2\), \(z=x+iy\). Write
\[
 P(z)=\prod_{j=0}^k(z-j),\quad
 G(z)=\int_0^\lambda(2e^{-s}-1)^k e^{zs}\,ds,\qquad
 C(z)=1-e^{-\lambda z}F_k(z)/k! .
\]
Then \(C(z)=e^{-\lambda z}P(z)G(z)/k!\). This is Taylor's formula for \((1+t)^z\) at \(t=1\) with the substitution \(s=\log(1+t)\). It also follows directly by integrating the derivative of the integrand. With \(G_j\) using exponent j, one gets \(zG_0=e^{\lambda z}-1\) and \((z-j)G_j=jG_{j-1}-1\) for \(j\ge1\).

For \(x\le 2k,\ y>0\), **the imaginary part of G is strictly positive**. Indeed \(g(s)=(2e^{-s}-1)^k e^{xs}\) has negative derivative in \(0<s<\lambda\). Its logarithmic derivative is \(x-k(1+1/(2e^{-s}-1))<0\). Integrate \(g(s)\sin(ys)\) by parts with primitive \((1-\cos(ys))/y\). The boundary terms vanish. The remaining integrand is nonnegative everywhere and positive on a small open interval.

Thus throughout this region a continuous real phase of C is
\[
 \Phi(z)=\sum_{j=0}^{k}\arg(z-j)+\arg G(z)-\lambda y.
\]
Every argument in the sum and the extra argument of G lies strictly between 0 and \(\pi\). Crucially, the sum is left unwrapped.

## 2. Opposite boundary signs

On the real segment \(0\le x\le2k\), \(|C(x)|<1\).

- For \(0\le x\le k\), \(|P(x)|\le k!\). If \(j\le x\le j+1\), the factors on the left contribute at most \((j+1)!\), those on the right at most \((k-j)!\), and their product is at most \(k!\) for \(0\le j<k\). The remaining integral after multiplication by \(e^{-\lambda x}\) is at most \(\lambda<1\).
- For \(k\le x\le2k\), the product and integral are nonnegative, while \(F_k(x)>0\) by its falling-factorial sum. Hence \(0\le C(x)<1\).

On the vertical line \(x=2k\) the phase satisfies
\[
 \sum_{i=k}^{2k}\arctan(y/i)
 <\frac{\pi}{2}+ y\sum_{i=k+1}^{2k}1/i
 \le\frac{\pi}{2}+y\log 2 .
\]
The final bound follows by integrating \(1/t\) or telescoping \(\log(i/(i-1))\ge1/i\). Therefore \(\Phi<3\pi/2\) there for every positive y.

Pick a small \(\delta>0\) and then \(\epsilon>0\) small enough that \(|C(x+i\epsilon)|<1\) for \(-\delta\le x\le2k\), using compactness. On \(x\le-\delta\) at height \(\epsilon\), each factor contributes at least \(\pi-\epsilon/\delta\). Reduce \(\epsilon\) if necessary so \((k+1)\epsilon/\delta+\lambda\epsilon<\pi\). Then \(\Phi>k\pi\) along that entire left edge.

Finally \(|C(z)|>1\) for all sufficiently large \(|z|\) in \(x\le2k\). The polynomial grows in modulus and \(|e^{-\lambda z}|\ge e^{-2k\lambda}\).

## 3. One root at each phase

Use the unit square with coordinates \(u,v\), mapped into the upper half-plane by
\[
 x=(1-u)(-\delta-Rv)+2ku,\qquad y=\epsilon+Ruv .
\]
The bottom is the segment with \(|C|<1\). At the top, either \(u\ge1/2\) and \(y\ge R/2\), or \(u\le1/2\) and \(x\le k-R/2\). Choose R large enough to make \(|C|>1\) everywhere on the top.

For every integer \(1\le j\le\lfloor k/2\rfloor\), use the continuous pair
\[
  |C|-1,\qquad \Phi-2\pi j.
\]
The first function is negative at the bottom and positive at the top. The second is positive at the left and negative at the right. The two-dimensional intermediate value theorem gives a common zero. Thus \(C=1\) and \(F_k=0\). Distinct j give distinct roots because the phase is a single real function.

Here is a short proof of the square principle used above. If the two functions had no common zero, their complex combination would admit a continuous square root on the square, by lifting a contraction through the complex exponential and halving the logarithm. Write the square root as \(a+ib\). The first function is \(a^2-b^2\), so b never vanishes along the bottom and a never vanishes along the top. The second is \(2ab\), so neither vanishes on the left or the right. At the two bottom corners a and b have matching signs on the left and opposite signs on the right. The sign of b agrees across the bottom. The sign of a must agree across the two sides and the top. Contradiction.

## 4. Exhausting the degree

Conjugating gives the same number of distinct roots in the lower half-plane. If k is odd, \(-1\) is an additional root because \(\binom{-1}j=(-1)^j\). This accounts for k distinct roots of a monic degree-k polynomial. None can repeat.

In [AlwaysSimple](AlwaysSimple.lean) separability over the complex numbers descends to the rationals and then extends to the fraction field of any characteristic-zero integral domain. A polynomial and its derivative are coprime there, so they cannot vanish together. This includes the binary integers. The same argument gives a nonzero integer resultant and discharges the hypothesis of the workshop’s zero-target deadline theorem.

## Unresolved

The complex count establishes simplicity. The [finite rule](ROOT-LAW.md) computes the binary count. A proof that all binary losses are even beyond the [checked parity range](PARITY.md) remains separate.
