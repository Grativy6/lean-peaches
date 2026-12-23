# A square test for the remaining offsets

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [See the closest case](outer.html) · [Lean boundary](LONG-PREFIX.md) · [Original calculation](outer_square.py) · [Independent arithmetic](outer_replay.py) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#the-square-check).

**Written reduction and finite evidence.** The Lean proofs in [NearbyLoss](NearbyLoss.lean) leave a small set of possible failures in the second interval. This note goes further. Subject to the quadratic reduction below, the computations exclude all remaining failures at **28 through 511 appended zeros**, hence give both full counts for every \(1\le t\le2B\) in that finite range of m. This extra step has no kernel replay. Both arithmetic methods rely on the same reduction.

## The surviving candidates

Let \(p=\lfloor\log_2 m\rfloor,\ c=2^p,\ B=2^{m-p},\ g=p+3\). Write \(v=v_2\). Suppose there is a loss at \(k=b+2^m t\), \(b=0,1\), with \(B<t\le2B\). The [earlier proof](LONG-PREFIX.md) gives \(t=B+u\) with u odd. Its sample and address obey
\[
 c\le i<2c,\quad S=S_b(i)=1+bi,\quad
 z=a-i=\frac{2^{m+i}u}{S},\qquad 0<(2^i-S)u<BS.           \tag{1}
\]
For clarity, the final Lean theorem exposes the coarser upper bound on u. In this note we keep the equality before that last weakening. In [restricted](NarrowSliver.lean) the contradiction with the smaller sample uses \(q=p\). The division in [discrete_difference](ThresholdBits.lean) takes the positive difference \(2^{m+i}t-S(a-i)\) divisible by \(2^{2m+i-p}\). It is strictly below twice that modulus. So the quotient is one and (1) follows, including the sharper strict inequality from \(a-i<2^mt\).

Set \(J=4m-p+2\) as in [failure](NearbyLoss.lean). In particular \(J+1<2^g\) and \(a>J\). A necessary condition from that proof is
\[
 v\left(\sum_{j=0}^J \frac{w_j(k)}{a-j}\right)\ge 2m,
 \qquad w_j(y)=(-2)^j\binom yj .                             \tag{2}
\]
This is a short rational test, even for very large k.

## Derivation

Use the sign \(\sigma=(-1)^b\), \(D=i\binom{i-1}b\), \(N=2^m t\), and \(H_j=\sum_{r=1}^j 1/r\), \(H_0=0\). Put \(J_*=8c-2\) and
\[
 T_1=\sum_{\substack{0\le j\le J_*\\j\ne i}}\frac{w'_j(b)}{i-j},
 \qquad T_2=\sum_{j=0}^b\frac{w_j(b)}{(i-j)^2}.
\]
The derivative is taken in the allowance. Define
\[
 C_{b,i}=2^p\left[
 H_{i-b-1}-H_b+\frac{\sigma D}{S}T_1-
 \frac{\sigma D\,2^i}{S^2}T_2\right],\qquad n=m-3p-10.
\]
The key necessary condition is
\[
                         C_{b,i}u^2\equiv 1\pmod {2^n}.       \tag{3}
\]
We use rational congruences in the sense of order at two. The computation explicitly checks that every reduced coefficient denominator is odd. Throughout the tested range \(n\ge6\).

Here are the error estimates. Write \(O_2(h)\) for any term of order at least h. The first product identity of [the tie proof](TIE.md) gives
\[
 D w_i(b+N)=-\sigma2^i N\left(1+(H_b-H_{i-b-1})N+O_2(2m-2g)\right).
\]
Indeed each nonconstant factor is N divided by an integer smaller than \(2^g\), up to sign. Terms using at least two such factors pay the stated cost.

Remove i from (2) and call the remaining sum T. For \(j\ne i\) in this sum, \(v(i-j)<g\). We also have \(v(S)\le p+1\), so \(v(z)=m+i-v(S)\ge m\), and \(v(a-j)=v(i-j)\). Expanding the numerator and denominator to first order gives
\[
 T=\sigma S/D+N T_1-zT_2+O_2(2m-3g).
\]
The constant is [pole_value](PoleShift.lean). Every coefficient of \(w_j(b+Y)\) is integral at two since \(v(j!)\le j\). A second-order numerator remainder costs at least \(2m-g\) after division. A product of the two first-order changes costs at least \(2m-2g\). The exact denominator remainder is \(z^2/((i-j)^2(a-j))\), of order at least \(2m-3g\). The coefficients in \(T_2\) above b vanish. For \(J<j\le J_*\) the derivative is
\[
 w'_j(b)=-\sigma\,2^j/(j\binom{j-1}b).
\]
As b is 0 or 1, its order is at least \(j-2g\). Thus extending the linear sum from J through \(J_*\) costs at least \(m+J+1-3g\ge2m-3g\). This makes the coefficient reusable at each fixed p.

Multiply (2) by \(\sigma D z/2^{2m+i-p}\). The result has order at least \(m+p-v(S)\ge m-1\). On the other hand the expansion is
\[
 -1+2^p\left[(H_{i-b-1}-H_b)t^2+
        \frac{\sigma D}{S}utT_1-
        \frac{\sigma D\,2^i}{S^2}u^2T_2\right]+O_2(n).
\]
The constant −1 is exactly \(-2^p(t-u)/2^m\). The two product errors have order at least \(m+p-2g\) and \(m+p-v(S)-3g\), respectively. The latter is at least \(m-3g-1=n\). Finally \(t-u=2^{m-p}\), each harmonic sum has order at least \(-g\), and \(v(T_1)\ge-g\) by integrality of the derivative coefficients. Replacing both remaining t factors by u costs at least \(\min(m-g,m-g-v(S))\ge n\). This proves (3) at the stated precision.

## Arithmetic replay

For each fixed p and i, the [first method](outer_square.py) uses the cube of the least common multiple through \(J_*\) to evaluate \(T_1\) with integer divisions. It lifts every solution of (3) one bit at a time, keeps exactly the u meeting (1) and integrality of z, and tests (2) by modular arithmetic. It also checks the normalized expansion at 80 independent control values, including addresses outside the size restriction. Failures of the divisibility checks abort the calculation.

The [second method](outer_replay.py) obtains the same finite coefficients in a different way. Put
\[
 U_s=\sum_{j=1}^s 2^j/j,\qquad A_i=\sum_{j=1}^{i-1}2^j/(i-j),
 \qquad A_{i+1}=2A_i+2/i .
\]
Partial fractions give the following exact forms. In this display write \(K=J_*\).
\[
 \begin{aligned}
 C_{0,i}/2^p &= H_{i-1}-A_i-U_K+2^i U_{K-i},\\
 C_{1,i}/2^p &= H_{i-1}-1-\frac{A_i-1+2iU_{K-1}-(i-1)U_K-2^i U_{K-i}}{i+1}
                +\frac{2^i}{(i+1)^2}.
 \end{aligned}
\]
For the second line isolate \(w'_1(1)=-2\) and use \(i(i-1)/(j(j-1)(i-j))=i/(j-1)-(i-1)/j+1/(i-j)\).

For odd u, (3) requires \(C_{b,i}\equiv1\bmod 8\). Start with the sign that gives \(u\equiv1\bmod4\). In lifting through bit d with \(d\ge3\), adding \(2^{d-1}\) toggles exactly bit d of the square modulo \(2^{d+1}\). Therefore one representative modulo \(2^{n-1}\) and its negative describe all solutions. The second method reduces this one lift to each required precision, then evaluates (2) as an exact rational number with ordinary binomial coefficients.

Both methods agreed on all 992 coefficient residues, 174,208 choices of \((m,b,i)\) and the 64 addresses left after the square, size and divisibility filters. There were eight addresses per start at each of \(m=28,29,30,31\). No address survived those filters from 32 through 511. The closest case was \(m=30,\ b=1,\ i=19,\ u=1975\). Its allowance was 72,059,714,678,030,337, its address was 55,591,307,900,354,579, and its short sum had order 40 against the required 60.

## Unresolved

The [two records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#the-square-check) independently replay the arithmetic. They share the necessity argument above. A kernel-checked bridge to (3) and a uniform proof or counterexample beyond the finite range are still needed.
