# Every finite outside example admits a cheaper one

[Result](README.md) · [Scale and assumptions](uniform.md) · [Lean calculation](Descent.lean)

Fix the true pair of readings of any finite outside competitor satisfying the stated allowances. Write its initial angular factor as $F$. Use the [workshop definitions](../energy-cost/heat.md) of initial energy $E$, pressure $P$, signed turn $T$ and signed speed $V_F(r)=r F_3(r^2)$. An exterior maximizer $R$ must exceed 60,000 by the [earlier local bounds](../fixed-clock/rounded.md). Take $\sigma$ so that $\sigma V_F(R)>0$.

## Only one inner peak can tie

Let $B$ be the zero-error flow. The [nominal derivative formula](../fixed-clock/threshold.md) has the form $V'_B(r)=A e^{-r^2/(2v)}S(r^2)$ where $S$ decreases on the positive half-line. The derivative at 2.9 exceeds 0.000297, and at 3 it is below −0.000842. On $[2.9,3]$ the second derivative is below −0.01035. [Outward checks](../../EVIDENCE.md)

For $H=F_1-B_1$, $\|H\|_0^2\le3\cdot10^{-6}/128$. Here $\|\cdot\|_0$ is the ordinary squared-radius $L^2$ norm, with no factor of one half. The [heat estimate](../fixed-clock/rounded.md) bounds the signed derivative perturbation through radius 3 by 0.000180. Differentiating once more gives the multiplier $Z_1+r(Z_1^2/4-1/2)$ for a centered normal of variance 2. Its second moment is $2+r^2/2$. Cauchy and the density bound $1/4$ give a second derivative perturbation below 0.000196.

Signed speed starts at zero and increases strictly through 2.9. It is positive throughout $[2.9,3]$ by the nominal endpoint values and the speed bound. Its derivative on that last interval decreases strictly through zero. Thus the absolute speed on the inner disk has a unique maximizer $s\in(2.9,3)$ with positive sign. This reasoning also applies in the [energy completion](closure.md).

## Four independent first variations

Combine duplicate widths and discard zero strengths. Denote the remaining positive widths by $a_i$ and signed strengths by $c_i$. Probe the first variations by adding a unit-strength term of width $b>0$. Up to the indicated fixed scaling the four rows are
$$
\begin{aligned}
 E'/\pi&=\sum_i c_i/(a_i+b)^2,\\
 P'&=\sum_i\frac{c_i}{(a_i+2)(b+2)(a_i+b+4)},\\
 T'&=\frac{7/2}{(b+37/8)(b+93/8)},\\
 D'&=\frac{\sigma R e^{-R^2/(b+6)}-s e^{-s^2/(b+6)}}{(b+6)^2}.
\end{aligned}
$$
Here $D=\sigma V(R)-V(s)$ is a signed linear comparison at the two fixed radii. The rows follow by differentiating the [energy formula](../../../total/MixedEnergy.lean), [pressure pairing](../../../total/PressureNorm.lean) and [turn integral](../../../total/Accumulation.lean).

The rows are independent on any open interval of positive $b$.

1. Set $u=1/(b+6)$. In a proposed linear relation, clear the rational denominators and extend the resulting polynomial-exponential identity from an interval to the real line by its convergent Taylor series. As $u\to+\infty$ the exponentially decaying terms force the polynomial part to vanish identically. The two exponents are distinct, so the comparison coefficient is zero.
2. In the rational relation the energy row has a nonzero double pole at each $-a_i$. Both other rows have only simple poles. Hence the energy coefficient vanishes.
3. If the pressure and turn rows were proportional on the interval, the relation would hold at every positive width by rational identity. In the time-one unweighted inner product the rows act as $F_1$ and $K/2$, where $K=16B_1$. Their difference after scaling lies in the same finite Gaussian span and would be orthogonal to itself. Thus $F_1$ would be proportional to $K$. Uniqueness of the finite exponential representation makes the entire flow proportional to $B$. The turn is positive and that flow’s fastest ring lies inside, a contradiction.

The column contributed by the direction $F$ itself is nonzero because $T(F)>0$. Extend it to a basis of four columns by at most three new widths chosen from any specified open interval of positive widths. Linear independence on that interval ensures the extension exists. The direction $F$ only rescales existing strengths.

## Repair the pressure exactly

In that span choose directions $G,J$ whose four rows are $(-1,0,0,1)$ and $(0,1,0,0)$, respectively. For $F+tG+uJ$ the turn stays fixed, and the comparison increases by exactly $t$. The pressure change is
$$
 u+A t^2+2B' t u+C u^2,\qquad A=P(G)>0 .
$$
A nonzero finite mixture cannot have zero pressure on a slice, so $A$ is strictly positive. For every sufficiently small $t>0$, taking $u=0$ and $u=-2At^2$ gives opposite signs. An intermediate $u=O(t^2)$ matches the original pressure exactly. The energy decreases by $\pi t+O(t^2)$. [Descent.adjust](Descent.lean) verifies the correction and a general small-error allowance.

The comparison at the original inner maximizer is enough. In a fixed neighborhood of $s$ the inner speed remains positive and the gain $\sigma V_G(R)-V_G(r)$ exceeds $1/2$ by continuity. The $uJ$ term is uniformly $O(t^2)$. Outside the neighborhood the original advantage over the remaining compact disk is strictly positive by uniqueness. Small perturbations preserve it. Therefore the corrected flow strictly beats the entire disk at $R$, even if the original comparison was a tie.

This proves that no finite outside example minimizes energy. The operation can be repeated. It does not assert that a particular sequence of improvements converges to the global infimum.

## Numerical controls

[perturb.py](perturb.py) solves rational first-variation systems and checks the signed comparisons by outward arithmetic. The first control starts at a width-26 swirl with the same observation times and different numerical values. The perturbation keeps its readings and preserves its strict advantage beyond radius 3. The second uses an inside two-term flow within the one-ppm allowances and improves a fixed comparison. It remains an arithmetic control, without a claim of escape. [Results](../../EVIDENCE.md)
