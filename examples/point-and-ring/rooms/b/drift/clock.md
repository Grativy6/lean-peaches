# Which calibration ages can work?

[Example](README.md) · [History reduction](history.md) · [Checks](MAP.md)

## Keep the final debit fixed

Let the wave be measured at a fixed time $T$. Allow one purchase as justified by the history reduction. Write $J(s)=\int_0^s e^{-\lambda(s-v)}P(v)\,dv$ with $P>0$, and fix the charge $C\in(0,J(T))$ removed from the wave budget. A purchase of age $\Delta=T-s$ costs $R=C e^{\lambda\Delta}$ at its own time. The latest-time equivalent of the whole earlier battery is
$$
 A(s)=e^{-\lambda(T-s)}J(s)=\int_0^s e^{-\lambda(T-v)}P(v)\,dv.
$$
It increases strictly from 0 to $J(T)$. The affordable ages form the closed interval $[0,T-A^{-1}(C)]$. Ignoring the option to keep the old bound for a moment, the final angular uncertainty is
$$
 d_C(\Delta)=\sigma e^{-\lambda\Delta/2}/\sqrt C+\omega\Delta.
$$
At positive leakage and drift it is strictly convex. Clamp
$$
 \Delta_0=\frac{2}{\lambda}\log\frac{\lambda\sigma}{2\omega\sqrt C}
$$
to the affordable interval. At an interior optimum the original purchase has size $R=(\lambda\sigma/(2\omega))^2$. If leakage vanishes use age zero. With positive leakage and zero drift use the oldest affordable reading. In all cases one may discard the purchase and use the old bound for free. This is an exact age rule for each fixed final debit, not a rule forcing any debit to be spent.

## A strict change of answer

Take $a=b=2,\ \nu=1/2,\ C_{\rm swirl}=1$, and the parameters of [the example](README.md). Then
$$
 P(s)=\pi(1+s)^{-5}e^{-4/(1+s)},\qquad U(T)=\frac{e^{-2/(1+T)}}{2(1+T)^2}.
$$
At $T=3/4,\ \lambda=5/4$, Lean checks $0.0161\le J(T)\le0.0163$, $J(1/4)>0.01$ and $e^{-5/8}\le0.536$. To check the integrals [BankBounds](BankBounds.lean) uses
$$
 r(t)=t-0.111t^2+0.862t^3-1.148t^4+0.786t^5-0.242t^6.
$$
The derivative of $e^{\lambda t}P(t)r(t)$ is $e^{\lambda t}P(t)$ times
$$
 r'(t)+\frac{1-10t+5t^2}{4(1+t)^2}r(t).
$$
The multiplier lies in $[0.996,1.004]$ through $T$. After clearing the positive denominator, both checks reduce to sums of nonnegative multiples of $t^j(3/4-t)^{8-j}$. Integrating from zero gives $0.996J\le Pr\le1.004J$.

With $V=W=U(T), h=0.00075,\sigma=0.009$, the early 0.01 purchase and $\omega=0.01$ leave at least 0.01074 and error at most 0.095 radian. [EarlyPurchase](EarlyPurchase.lean) verifies the strict sign guarantee. The old ±6.8° bound fails. For an improved fresh angle $d$, use
$$
 M(d)=U(T)\sqrt2\sin(4(\pi/16-d))\le0.3(\pi/16-d).
$$
The wave bill then exceeds $\sigma^2/(\pi/16-d)^2$. Adding $\sigma^2/d^2$ gives at least $8\sigma^2/(\pi/16)^2>0.0168$ by convexity. [SameInstant](SameInstant.lean) checks this for every fresh split using the actual charge.

## Global drift threshold for this fixed experiment

Let $0\le\omega\le0.02$. Any actual purchase has $R\le J(s)\le J_0(\infty)<0.044$. Throughout the feasible age interval,
$$
 d'_C(\Delta)=\omega-\lambda\sigma/(2\sqrt R)<0.
$$
The best age for each $C$ is therefore the oldest, using every available unit at time $s=A^{-1}(C)$. A purchase requiring more than the battery contains is never considered. Any tolerance attainable at an even higher drift is also attainable at 0.02, so ruling out 0.02 excludes all faster rates as well.

Put
$$
 W(s)=J(T)-A(s),\quad d(s)=\sigma/\sqrt{J(s)}+\omega(T-s),\qquad
 m(d)=\cos(4d)-\sin(4d).
$$
On $0<d<\pi/16$ consider
$$
 S(s,\omega)=\frac{U(T)^2 W(s)\,m(d(s))^2}{16h^2}.
$$
Set $S=0$ when $s=0$, $s=T$, or $d\ge\pi/16$. The free prior fails, so a sign guarantee is possible exactly when $\max_s S>1$. A paid setting worse than the prior cannot pass.

**Why there is just one peak to check.** The [enclosures](certificate.py) give $W(0.6)<16h^2/U(T)^2$ and $J'(0.6)>0$. No later calibration can win because $W$ decreases. On $(0,0.6]$ the charge rises, since $(e^{\lambda s}J')'=e^{\lambda s}P'<0$. There $J''=P'-\lambda J'<0$, so $d$ is decreasing and convex. On the live interval $\log m$ is decreasing and concave, hence its composition with $d$ is concave.

For $f(s)=e^{-\lambda(T-s)}P(s)$, one has $-5/16\le f'/f\le1/4$ on the experiment. Therefore $W=\int_s^T f\le T e^{T/4} f(s)< f(s)$. Thus
$$
 (\log W)''=-\frac{f}{W}\left(\frac{f'}f+\frac fW\right)<0.
$$
It follows that $\log S$ is strictly concave on the relevant live interval. Its derivative in $s$ is
$$
 -\frac fW+8\frac{\cos(4d)+\sin(4d)}{m(d)}
 \left(\omega+\frac{\sigma(P-\lambda J)}{2J^{3/2}}\right).
$$

**How the cutoff was enclosed.** Success is monotone in drift. At a boundary with score one, a maximizing purchase has positive age and live angle, so a smaller drift strictly improves that score. Continuity on the compact time interval gives a unique transition. [certificate.py](certificate.py) checks
$$
 0.01371517719<\omega_*<0.01371517720,\qquad
 0.26349627<s_*<0.26349631 .
$$
At the lower drift, $s=0.26349629$ gives a score above 1. At the upper drift the derivative signs trap the maximum inside the time bracket. The supporting tangent to $\log S$ at that same trial time bounds the score throughout the bracket strictly below 1. The derivative signs hold for the whole drift bracket. At the exact transition the strict guarantee fails.

For the high-precision integral enclosures substitute $x=v/(1+v)$ in $J(t)$. The integral becomes $\pi e^{-4-\lambda t}\int_0^{t/(1+t)}(1-x)^3 g(x)\,dx$, where $g=\exp(4x+\lambda x/(1-x))$. Its coefficients satisfy $b_0=1,\ nb_n=4b_{n-1}+\lambda\sum_{j=1}^n j b_{n-j}$. Integrate through degree 134 exactly. With $a=t/(1+t)$, positivity bounds the omitted integral by $1000a(a/(3/4))^{135}$ since $g(3/4)<1000$. The separate [physical-time control](control.py) uses quadrature and direct search. Its rounded outputs agree with the bounds.
