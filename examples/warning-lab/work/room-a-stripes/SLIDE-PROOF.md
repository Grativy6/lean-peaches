# How the exceptional multipliers are bounded

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Examples and statement](COPIES.md) · [Exact variables in Lean](SlideRange.lean) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#copies). This argument uses finite polynomials, integer divisibility and the existing simple-root theorem. It needs no infinite series in the address or the allowance.

Fix \(b\ge0\). Put \(k=b+2^m t\), \(1\le t\le 2^\ell\), \(3\ell\le m\), and write \(v=v_2\), with a lower bound on the order understood to include zero. Let
\[
 F_b(X)=b!\sum_{j=0}^b\binom Xj,\qquad
 w_j(k)=(-2)^j\binom kj,\qquad h(k)=k-\#\operatorname{places}(k).
\]
We want to bound the number of multipliers t for which \(h(k)\ne h(b)\).

## 1. A change requires an unusually high reading

Take \(n=\max(2,3b)\), \(R=m+\ell+1,\ H=(n+2)m,\ J=H+R\). Put
\[
 B_j(X)=\prod_{i=0}^j(X-i),\qquad
 U_{k,J}(X)=\sum_{j=0}^J w_j(k)
      \prod_{\substack{0\le i\le J\\i\ne j}}(X-i),\qquad
 M_k(a)=\sum_{j=0}^{J}\frac{w_j(k)}{a-j}.
\]
For \(a>J\) we have \(U_{k,J}(a)=B_J(a)M_k(a)\).

Choose g with \(2J<2^g\) and enough room for the [old tree comparison](EveryEnding.lean). That comparison forces a new seed at some \(2^g\le a\le k\) if the deficit changes. The [first moment gate](SeedFloor.lean) gives order at least \(\lceil a/2\rceil-\lfloor\log_2 a\rfloor\) for the full sum omitting a. For \(k<2^R\) and \(j>J\) each omitted term other than a has order at least \(j-R\). Thus
\[
 J<a\le k<2^R,\qquad v(M_k(a))\ge H,\qquad
 v(U_{k,J}(a))\ge V+H,\qquad V=v(J!).
\]
The last inequality uses \(B_J(a)=J!\,a\binom{a-1}{J}\). [SlideSeed](SlideSeed.lean) and [changed_reading](ClearSamples.lean) give these tests. Only one address per changed multiplier will be needed.

## 2. No address can be too close to a small sample

Use an integer e much smaller than m and larger than \(b+2g\), with the precise bounds below. Suppose \(v(a-i)\ge e+1\) for some \(0\le i\le J\). Every other denominator has the order of \(i-j\), less than g. Remove the term i from \(M_k(a)\) and call the remaining sum T. Then
\[
 (a-i) M_k(a)= w_i(k)+(a-i)T .
\]
If \(i\le b\), the old weight is nonzero of order at most \(b+g\). Its change has order at least m, while \((a-i)T\) has order at least \(e-g\). This contradicts the required reading.

Suppose \(i>b\). Write \(W=b+1+gb\) and \(L=i\binom{i-1}{b}\). At the old allowance and the sample i itself, the remaining sum \(T_0\) satisfies
\[
 LT_0=(-1)^b S_b(i),\qquad S_b(i)=\sum_{j=0}^b\binom ij,\qquad 0<S_b(i)<2^W .
\]
For \(g\le d\le\min(m,v(a-i))\), [rest_shift](PoleRest.lean) gives \(v(T-T_0)\ge d-2g\) by subtracting terms. First use \(d=e\), where \(e-2g\ge W\). Then \(LT\) has the same order as \(LT_0\). Since \(w_i(b)=0\) and \(2^m\mid w_i(k)\), the high reading forces \(v(a-i)\ge m-W\).

Use the improved order in that comparison a second time. The [weight derivative](PoleShift.lean) gives
\[
 Lw_i(k)\equiv-(-1)^b2^i(k-b)\pmod{2^{2m}} .
\]
Indeed the falling factorial has a simple zero at b. Its derivative is \(b!(-1)^{i-1-b}(i-1-b)!\). Multiplication by \((-2)^i\) pays the binary order of \(i!\) in the second-order remainder. Combining the two estimates gives [displacement](PoleLimit.lean),
\[
 S_b(i)(a-i)\equiv 2^i(k-b)\pmod{2^{2(m-W)-2g}} .
\]
The left side is positive and below \(2^{R+W}\). Hence \(m+i<R+W\), since otherwise both sides would be divisible by \(2^{R+W}\). The budget \(2R+W\le2(m-W)-2g+m\) now makes **both** sides smaller than the modulus. Equality is impossible. We have \(S_b(i)\le2^i\) and \(0<a-i<k-b\). [BeyondAllowance](BeyondAllowance.lean) checks this conversion to ordinary size. This leaves
\[
 v(a-j)\le e\quad(0\le j\le J).
\]

## 3. The remaining addresses form at most b groups

The weight changes are multiples of \(2^m\). Clearing the old denominators in the short reading gives \(v(F_b(a))\ge p=m-e\), since
\[
 F_b(a)=(-1)^b B_b(a)\sum_{j=0}^{b}\frac{w_j(b)}{a-j}.
\]
At b = 0 this is already impossible. For positive b put \(q_0=1+v(\operatorname{Res}(F_b,F'_b))\). The resultant is nonzero by [simplicity](AlwaysSimple.lean). Group a by its remainder modulo \(2^{q_0}\).

Here is the [integer interpolation test](ManyValues.lean) used twice in the proof. Suppose all coefficients from index n on are divisible by \(2^h\). At n distinct integer arguments with pairwise difference orders at most L, suppose the polynomial values are divisible by \(2^{h+nL}\). Then **every** coefficient is divisible by \(2^h\). Subtract the value at the first argument and divide the polynomial by the corresponding monic linear factor. Each remaining value loses at most L digits. Working from the leading coefficient down shows that the coefficient bound now holds from index \(n-1\). Induct and put the subtracted constant back.

Apply this test with \(n=b+1,h=1,L=q_0\) to one representative of each group. If there were at least \(b+1\) groups, the monic \(F_b\) would have even leading coefficient. Within a group the resultant bound gives \(v(F'_b(a))<q_0\). A first-order expansion of \(F_b\) at a then gives \(v(a-a')\ge p-q_0\) for any two addresses in that group. [OldClasses](OldClasses.lean) checks the grouping and improvement.

## 4. Recover an exact line inside a group

Choose a representative y in the group. Write \(d=m-2e\), so every address agrees with y modulo \(2^d\). Use
\[
 I_j(t)=w_j(b+2^m t)-w_j(b).
\]
[ShiftTerms](ShiftTerms.lean) uses the second finite difference to prove \(v(I_j(t)-tI_j(1))\ge 2m\). Moving a denominator from a to y costs at most two orders of size e. The change itself contributes d digits. Consequently
\[
 \sum_{j\le J}\frac{I_j(t)}{a-j}\equiv
 t\sum_{j\le J}\frac{I_j(1)}{y-j}\pmod{2^{m+d-2e}} .
\]
Move the multiplier \((-1)^b B_b(a)\) to y in this change term and expand \(F_b(a)\) to first order. [ShiftLaw](ShiftLaw.lean) gives a rational \(\lambda\), the same throughout the group, with
\[
 F_b(y)+F'_b(y)(a-y)+t\lambda\equiv0\pmod{2^u},
 \qquad u=2m-6e.
\]
Take three samples \((t_i,a_i)\). Subtract two equations from the third and eliminate \(\lambda\). The determinant
\[
 (a_1-a_0)(t_2-t_0)-(a_2-a_0)(t_1-t_0)
\]
has order at least \(u-v(F'_b(y))\), yet its absolute value is below \(2^{R+\ell+2}\). It is zero. [SmallSlope](SmallSlope.lean) obtains a single line through all samples as soon as there are two distinct inputs. Cancel the power of two in the input difference. Write the equation as
\[
 q a=c+rt,\qquad q\ \text{odd},\quad |q|\le2^\ell,\quad
 |c|\le2^{R+\ell+1},\qquad v(r)\ge d-\ell=e+z .
\]

## 5. Too many samples force the wrong intercept

Use the integer polynomial in T obtained by clearing the denominators in
\[
 P(T)=J!\,q^J U_{b+2^m T,J}\big((c+rT)/q\big).
\]
At each sampled t, \(v(P(t))\ge 2V+H\). To bound its coefficients write \(P(T)=Q(2^zT)\). Fix one sample \(a_0\). In Q the linear factor for i is \(c-qi+(r/2^z)T\), with both coefficients divisible by \(2^{v(a_0-i)}\). These orders sum to at least V, and omitting one costs at most e. Each cleared weight contributes at least V more, since \(v(j!)\le j\). Thus the coefficient of degree j in P has order at least \(V+(V-e)_++zj\), with the positive part used for the product. [SecantValue](SecantValue.lean) · [SecantCost](SecantCost.lean).

With n samples the interpolation test at \(L=\ell\), together with \(zn+n\ell\le H\), forces the constant to obey the high-coefficient bound at n. Remove the factor \(J!\). The remaining product from \(b+1\) through J costs at most \(V+2e\). Indeed the orders are unchanged at \(a_0\bmod 2^{e+1}\), a number strictly above J. Apply the formula for \(B_J\) in section 1, whose extra two factors each cost at most e. [SecantBridge](SecantBridge.lean) · [SecantFactors](SecantFactors.lean).

We get an integer
\[
 Y=q^b(-1)^bF_b(c/q),\qquad
 v(Y)\ge zn-3e,\qquad |Y|\le 2^{b(R+\ell+5)}.
\]
The size bound follows term by term from the interpolation product and \(\binom bj\le2^b\). The precision beats this size, so \(Y=0\). The [complex-root count](PhaseCount.lean) accounts for \(2\lfloor b/2\rfloor\) nonreal roots and gives the last one at −1 when b is odd. Therefore \(c=-q\) and b is odd. [SmallIntercept](SmallIntercept.lean) checks both steps.

## 6. The one possible real zero

The line now forces \(2^{e+z}\mid a+1\). For odd k the full alternating sum with denominator \(j+1\) vanishes. In contrast,
\[
 T_b=\sum_{j=0}^b\frac{w_j(b)}{(j+1)^2}>0.
\]
In ordinary rational order, \(T_0=1\) and
\[
 (b+2)T_{b+1}-(b+1)T_b
 =\sum_{j=0}^{b+1}\frac{w_j(b+1)}{j+1}
 =\frac{1-(-1)^{b+2}}{2(b+2)}\ge0.
\]
[NegativeSlope](NegativeSlope.lean) proves the sign and the truncation bound. Add the short alternating sum to \(M_k(a)\) and divide by \(a+1\). The result has order at least \(H-R\). But it equals
\[
 \sum_{j=0}^J\frac{w_j(k)}{(a-j)(j+1)}
 \equiv -T_b\pmod{2^{e+z-3e}}.
\]
The fixed order of \(T_b\) is below both bounds. [NegativeExclusion](NegativeExclusion.lean) rules this out. So each group has fewer than n samples. [ShiftGroups](ShiftGroups.lean) and [ClearSamples](ClearSamples.lean) give the total cap \((n-1)b\).

## 7. Choosing the widths

The following choices are the ones used in [SlideRange](SlideRange.lean), with \(\mathrm{bits}(m)=m.\mathrm{log2}+1\) in Lean.
\[
 \begin{aligned}
 g&=50+2(n+5)+\mathrm{bits}(m),\\
 e&=100+(b+1)!+(b+1)q_0+|v(T_b)|+b+1+(b+3)g,\\
 z&=m-\ell-3e .
 \end{aligned}
\]
The sufficient check is \(e^2<m\). [SlideBudget](SlideBudget.lean) verifies all the inequalities including \(zn>b(R+\ell+5)+3e\). For fixed b the check eventually holds by \(\mathrm{bits}(m)^2/m\to0\). This yields the [multiplier bound and the passage to density one](COPIES.md) without any assumption on the root counts of the translated polynomials.

## Unresolved

These precision estimates do not aim for an optimal multiplier width, exception count or first successful shift. The loss of roughly \(\ell\) digits when taking a secant and the ordinary determinant bound are two concrete places to look for sharper estimates.
