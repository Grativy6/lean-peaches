# The term after the leading energy cost

[Notation](uniform.md) · [Leading law](frontier.md) · Numerical bounds

Let $s_*$ be the nominal maximizing radius and $M=V_B(s_*)$. The time-one vector measuring signed speed at $s_*$ is $G_{s_*}(q)=s_* q K_2(s_*^2,q)$. Write
$$
 g=G_{s_*}-128 M B_1,\qquad D=\|g\|_0^2,\qquad
 L=\frac{\pi M^4}{2\Gamma^2}.
$$
Here $g\perp B_1$ in ordinary $L^2(dq)$. The sharp expansion is
$$
 \boxed{E_*(p,d)=\frac{z^4L}{\eta}
       +E(B)-\frac{2\pi M^2 D}{\Gamma^2}+o(1).}
$$
The first constant correction adds the initial energy of the nominal flow. The subtraction accounts for a small change that lowers the inner maximum while leaving the turn fixed.

## Accuracy needed from the remote kernels

For an almost least-energy sequence the [leading comparison](frontier.md) gives $R\asymp1/\eta$, $E\asymp1/\eta$ and convergence of the balancing parameter to $\lambda_*$. The same facts apply to a sequence approaching the infimum to within $o(1)$ in **absolute** energy. Work on $\lambda\in[1.20,1.22]$ from some point on.

In the geometric expansion of $1/(1+\lambda u)$ around $u=1/2$, take $N=\lceil1.5\log(1/\eta)\rceil$ terms. The ratio in absolute value is at most 0.38. The sum of absolute monomial coefficients of this truncated polynomial is $O(1.14^N)$ by the binomial formula. Hence its uniform error is $O(0.38^N)=o(\eta^{5/4})$.

The three normalized [kernel products](../energy-cost/heat.md) differ from their leading moments by $O((i+j)/R^2)$ for heat times $i,j$ of order $N$. To use that earlier calculation with growing times, note that its constants depend only on $\beta\le\alpha$ and $\alpha\le1/2$ in the moment argument. Both hold eventually since $N/R^2\to0$. The total error after forming each signed quadratic expression is
$$
 O\big(N\,1.14^{2N}/R^2\big)=o(\eta^{5/4}).
$$
Thus these two errors are small enough even after growing coefficients and final division by $\eta$.

Products with each fixed central profile are smaller than every power of $\eta$. To see this, split squared radius at $R^2/4$. Below it the heat kernel contributes $\exp(-c R^2/N)$ for some fixed $c>0$. Above it the fixed central profile has exponential decay in squared radius. Polynomial factors in $R$, the coefficient sum and the extra weights do not affect the conclusion. This applies to all fixed test profiles below, which are finite exponential sums or fixed-radius heat kernels times polynomials.

## Lower bound with the central energy retained

Take a fixed $Q=T_1 Q_-$ for a finite Gaussian sum $Q_-$ and use $C(q)=q Q_-(q)$. For an initial profile $F$, set
$$
 A=\|F\|_1^2-2z\langle B,Q\rangle_1+\|Q\|_1^2,\qquad
 b=\sqrt{A/\eta},\quad \lambda=b^2/R^2.
$$
The [completion-of-squares calculation](../energy-cost/lower.md) gives
$$
 \|F-Q\|_1^2+b^2\|F_1-zB_1+C/b^2\|_0^2\le 2A+\|C\|_0^2/b^2 .
$$
Here $b\asymp1/\eta$. The pressure residual has nonnegative inner product with $B_1$, so dropping its component in the near comparison can only weaken the exclusion.

Use the dual split $Y=\lambda W_1,\ X=L_3-T_1Y$ from [the leading calculation](frontier.md) with the growing polynomial above. The price on the left after the shift of center is $zM-O(b^{-2})$. The squared dual norm is
$$
 \|X\|_1^2+b^{-2}\|\sigma qY-g\|_0^2
 =\frac{c(\lambda)+o(\eta)}R+\frac{D}{b^2}.
$$
All cross terms involving a distant kernel and a fixed central term are covered by the preceding split. The other $O(b^{-2})$ cost comes from pairing $C$ with $g$. Applying Cauchy and using $b^2=A/\eta$ gives
$$
 z^2M^2\le 2\sqrt\lambda\,c(\lambda)\sqrt{A\eta}+2\eta D+o(\eta)
 \le\Gamma\sqrt{A\eta}+2\eta D+o(\eta).
$$
Squaring and dividing by $\eta$ gives the desired lower expansion, with the central credit $\frac\pi2(2\langle B,Q\rangle_1-\|Q\|_1^2)$. The difference between $z$ and 1 in this bounded credit tends to zero.

Take the supremum of that credit **after** the limit. The possible $Q$ are dense at $B$. Their span contains exponentials of every rate $0<\nu<1/2$. Finite differences in $\nu$ include $q^j e^{-\nu q}$ in the closure. Taylor expansion with absolute majorant $e^{-(\nu-|h|)q}$ gives every rate $\nu+h$ with $|h|<\nu$. Iterating the doubling of the available open interval includes every finite Gaussian sum, in particular $B$. This gives the full credit $E(B)$ without requiring a uniform inverse heat estimate.

## Matching upper bound

Choose a **fixed** finite initial direction $U$ of zero turn and make the central flow $zB+\eta U$. Its squared pressure-residual norm is $\eta^2\|U_1\|_0^2$. The remaining budget for the distant term is
$$
 \eta'=\eta-\eta^2\|U_1\|_0^2 .
$$
The inner maximum is
$$
 M_\eta=zM+\eta V_U(s_*)+o(\eta).
$$
Indeed every maximizing point on the inner disk tends to the unique nominal peak by uniform convergence. Testing at that peak and then at an actual maximizing point sandwiches the first difference quotient. The sign is positive near the peak.

Fix $\lambda=\lambda_*$ and abbreviate $a,b,c$ by their values there, using $b$ now for the integral of the leading calculation. Choose the comparison radius
$$
 R=\frac{M_\eta^2 b}{\eta' c^2}(1+\eta^{5/4}).
$$
Use the growing polynomial on the upper side of the same construction. Project out the turn. Scale the remote vector to make the sum of the two residuals have squared norm exactly $\eta$. The cross term is smaller than every power, so the positive quadratic root differs from the scale ignoring the cross term by a negligible relative amount. At $R$ the signed speed is
$$
 M_\eta\sqrt{1+\eta^{5/4}}\,[1+o(\eta^{5/4})].
$$
The added speed on the inner disk is negligible. This gives a strict advantage. As in the [finite approximation proof](closure.md), the data can be matched by finite mixtures with that strict advantage and with $o(1)$ extra energy. The approximation accuracy may depend on the tolerance.

Since $ab/c^4=1/\Gamma^2$, the total initial energy is
$$
 E(B)+\frac{\pi M_\eta^4}{2\eta'\Gamma^2}+o(1).
$$
Expanding the quotient gives, beyond $z^4L/\eta$,
$$
 E(B)+\frac\pi{2\Gamma^2}\big(4 M^3\langle g,U_1\rangle_0+M^4\|U_1\|_0^2\big)+o(1).
$$
The quadratic is minimized at $U_1=-2g/M$. These time-one profiles are approximable by finite starting mixtures by the same density argument, this time in unweighted $L^2$. For the heat vector one may also truncate its convergent Gaussian series. Subtract the turn projection afterwards. Take the infimum over these fixed tests after the limit. This yields precisely the stated subtraction.

## Equal relative errors

If $p=d=e$, then $\eta=(3e-e^2)/128$ and $z=1-e$. Writing $C=128L/3$, the expansion is
$$
 E_*(e,e)=C/e+\left(E(B)-2\pi M^2D/\Gamma^2-11 C/3\right)+o(1).
$$
The [checked constants](../../EVIDENCE.md) put $C$ between 0.02376380914 and 0.02376380915. The parenthesis lies between 0.1311374999 and 0.1311375000. The error term has no explicit finite cutoff here. At one ppm the expression $z^4L/\eta+E(B)-2\pi M^2D/\Gamma^2$ exceeds the [known feasible cost](../energy-cost/upper.md). The nonzero remainder is physically relevant when certifying a cap.
