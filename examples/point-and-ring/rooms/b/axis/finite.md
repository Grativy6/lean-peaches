# A finite schedule can miss the crest

[Two clocks](clocks.md) · [Worked example](README.md) · [Audit](MAP.md)

**Hand theorem, 15 December 2026.** Fix the reference $B=K_2$ and Work’s class of finite signed mixtures with positive initial widths and no fixed bound on the number of components. Use exact real readings at nonnegative times. Ask whether radius 2 is fastest at time 3. An arbitrary finite list may include any of the following.

- Full velocity on circles, including all directions.
- Pressure on circles or at the center, normalized to vanish at infinity.
- Center spin $S_c=F(c,0)$.
- The signed tangential-speed derivative $D(t,q)=F(t,q)+2q\,\partial_q F(t,q)$ at positive squared radii, **excluding $(3,4)$**. At the point $(\sqrt q,0)$ this is $\partial_x v_y$. A misplaced center probe on this ray is included.
- Total energy $E_s$, any finite list of its time derivatives, and the coefficient sum $\sum c_i$ if desired.

**On the reference record the list certifies the peak precisely when it contains an actual energy value at some time $s$ and a center spin at $1+2s$.** With no matched pair, there are alternatives with exactly the same list and a unique fastest radius strictly below 2 or strictly above 2. One can require positive angular speed and a single fastest circle at every time. Individual expansion coefficients may have either sign.

This is stronger than the original [two endpoint energies and a finite list at time 3](../../../total/UnseenCrest.lean). It is specific to the listed observations. The direct derivative at the intended peak was excluded because the proof deliberately changes it.

## 1. Add the question as a row

A matched pair suffices by [the exact two-meter theorem](../../../total/AlignedAxis.lean). Otherwise, remove repeated measurements, including angular copies of the same radial data. Velocity at the origin is identically zero. For positive radii use angular speed, since multiplying by the known radius gives signed tangential speed. Include $F(3,4)$ as an extra reading if absent. Append the target $L=D(3,4)$, which vanishes on $B$.

Consider adding a small multiple of $K_a$ with $1<a<2$. Write $u=a+2t$, $v=2+2t$ at observation time $t$. The derivatives of the readings with respect to that multiple, at zero, are the following functions of $a$.

| Reading | First variation |
|---|---|
| Strength sum | $1$ |
| Spin at time $c$ | $(a+2c)^{-2}$ |
| $j$-th derivative of energy at $s$, $j\ge0$ | $\pi(-4)^j(j+1)!/(a+2+4s)^{j+2}$ |
| Angular speed at $(t,q)$ | $e^{-q/u}/u^2$ |
| Radial derivative $D(t,q)$ | $(1-2q/u)e^{-q/u}/u^2$ |
| Pressure at $(t,q)$ | $-e^{-q/v}e^{-q/u}/(uv(u+v))$ |

The energy row follows by differentiating the [cross energy](../../../total/MixedEnergy.lean). The pressure row uses both cross terms in [the pressure formula](../../../total/Coaxial.lean). All the readings are at most quadratic in the new coefficients.

## 2. The rows are independent on any open width interval inside (1,2)

For distinct positive-radius pairs the functions $e^{-q/(a+2t)}$, together with 1, are independent over rational functions of $a$ with real coefficients. To see this, assume a shortest nontrivial relation on an open interval. Divide by one whole nonzero term, shrinking the interval to avoid zeros and poles. Differentiate. The constant 1 disappears. Minimality forces each remaining coefficient to vanish, so a nonzero rational $R$ must satisfy
$$
 R'/R=-(f_i-f_j)',\qquad f_i=-q_i/(a+2t_i)
$$
where the constant term may have exponent zero. The two sides are rational, so equality on the interval is a rational identity. The logarithmic derivative of a rational function has at most simple poles, as seen by factoring out the order of a zero or pole. The right side has a double pole at one of the distinct shifts or a nonzero double pole at their common shift. This is impossible.

Within one positive-radius pair divide by $e^{-q/u}/u^2$. The remaining functions are drawn from $1$, $1-2q/u$ and a nonzero constant times $u/(u+v)$. Their poles at zero and $-v$ separate the last two, leaving the constant. Here $q>0$ and $v>0$.

In the rational group the energy rows have poles of order $j+2$ at $-2-4s$. A center spin has a double pole at $-2c$. The sole duplication would be a matched energy and spin, excluded by hypothesis. Distinct orders at a common pole are separated from the highest order down. The remaining pressure rows at the center have simple poles at $-2t$ and $-2-4t$. The least remaining time has its first pole to itself. Remove that row and repeat. Any remaining constant coefficient vanishes.

## 3. Match the nonlinear readings exactly

For $n$ rows including $L$, choose $n$ distinct widths $a_i\in(1,2)$ with invertible evaluation matrix $J$. Such columns span $\mathbb R^n$, since a linear functional annihilating every column would contradict row independence. Choose a basis among them.

Set $F=B+\sum_i z_iK_{a_i}$. The **exact** change of readings is $Jz+Q(z,z)$ for a fixed bilinear map $Q$. For a small prescribed change $y$ only in the last component, solve
$$
 z=J^{-1}(y-Q(z,z)).
$$
If $\|J^{-1}\|\le M$ and $\|Q(v,w)\|\le C\|v\|\,\|w\|$, take any small radius $r>0$ with $2MCr\le1/2$ and $M\|y\|\le r/2$. This maps the closed ball into itself and contracts distances by at most one half. Iteration converges to an exact solution. Both signs of the last component are possible, with all other readings unchanged. This argument supplies finite solutions of the original equations, since every iterate and its limit use the same finite list of widths.

## 4. The alternative is still a single smooth crest

Choose $\sum |z_i|<1/40$. At any time put $b=2+2t,\ y=q/b,\ r_i=b/(a_i+2t)$, so $1<r_i<2$. The angular speed divided by the positive reference value is $1+\sum z_i r_i^2 e^{-(r_i-1)y}>0$. The radial derivative of tangential speed, divided by that same value, is
$$
 H(y)=1-2y+\sum_i z_i r_i^2(1-2r_i y)e^{-(r_i-1)y}.
$$
For $y\ge0$ each summand without its coefficient has derivative bounded in magnitude by $4(4+1+4)=36$, using $p e^{-p}\le1$ for $p\ge0$. Hence $H(0)>0$ and $H'<-1$. There is exactly one maximum, and the prescribed sign of $D(3,4)$ puts it on the chosen side of radius 2. This holds with arbitrarily small perturbations. There is no schedule-independent lower bound on the displacement in this argument.

## 5. A numerical-size certificate with exact inequalities

[The checker](check.py) uses eleven new widths from $13/12$ to $23/12$ at spacing $1/12$. It preserves the strength sum, energies at 0 and 3, the **derivative** of energy at 1, center spin at 3, velocity on $(t,q)=(0,1),(3,4)$, and pressure at $(0,0),(1,0),(3,4)$. It changes $D(3,4)$ to either $10^{-42}$ or $-10^{-42}$. Replacing the derivative of energy at 1 by energy itself would insert the missing matched pair.

The program scales energy and its derivative by $2/\pi$ and pressure by $-2$. The exponential terms are bounded by rational Taylor sums. For an integer matrix $A$ at scale $10^{120}$, every entry of $J-\widetilde J$ is bounded by $2\cdot10^{-120}$, where $\widetilde J=A/10^{120}$. Exact minors give $m=\|\widetilde J^{-1}\|_\infty$. The geometric series for the perturbed inverse gives $M\le m/(1-2nm10^{-120})\le10^{19}$. All scaled quadratic coefficients have magnitude at most one here, so $C=n^2$ suffices for the maximum norm. The ball $r=10^{-22}$ passes both contraction inequalities. This proves existence by the preceding argument. The script checks the bounds without rounding the tiny displacement to a visible plot.

## Unresolved

This result concerns each **finite** list separately. It does not provide a single adversarial flow for all future observations. A deterministic adaptive procedure that stops after finitely many exact checks on the reference follows the same path on the constructed alternative if that path has no matched pair. For noisy intervals strictly containing the reference values, the corresponding finite readings can be kept inside by continuity. A model restricting all mixture coefficients to be nonnegative or imposing a fixed component count changes the available perturbations.
