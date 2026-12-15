# The high-precision limits

[Fixed ten-ppm results](README.md) · [Count lower bound](contour.md) · [Realizable rows](witness.md) · [Nearest escape](../remote-radius/README.md)

Write $\varepsilon,d\ge0$ for the pressure excess and turn shortfall as dimensionless fractions. Put $\delta=\varepsilon+2d>0$. The [time-one constraints](../remote-radius/distance.md) become
$$
 \|Y\|^2\le1+\varepsilon,\qquad
 \langle b,Y\rangle\ge1-d,\qquad
 \|Y-b\|^2\le\delta .
$$
Let $N_*$ be the least number of widths admitting a fastest radius outside $(1,3)$. Let $R_*$ be the infimum of such exterior maximizing radii over all allowed finite mixtures, with no count cap. The two optimizations can use different flows.

Along every way of letting $\delta\downarrow0$,
$$
 \boxed{\delta N_*\longrightarrow \pi/(8e)},\qquad
 \boxed{\delta R_*\longrightarrow \sqrt{\pi/2}/e}.
$$
These are leading terms. They do not replace the certified finite-size estimates.

## The evaluation price per exponential

Let $C_m$ be the supremum of $|f(1)|^2/\|f\|_2^2$ over nonzero sums of at most $m$ real decaying exponentials. Scaling gives the same price for $t|f(t)|^2$ at any positive $t$. The [contour bound](contour.md) gives $\limsup C_m/m\le1/\pi$.

For the matching lower limit, define the probability density on $u\ge0$
$$
 \rho_m(u)=e^{-mu}\sum_{j=0}^{m-1}L_j(mu)^2.
$$
The [finite-difference argument](witness.md) with $x=mu$ shows $C_m/m\ge u\rho_m(u)$ for every $u>0$. We need a lower bound on a supremum, so averaged values around $u=2$ suffice.

For fixed integer $k\ge0$, the $k$-th moment of $\rho_m$ is
$$
 \frac1{m^{k+1}}\sum_{j<m}\langle L_j,x^k L_j\rangle_{e^{-x}} .
$$
In the Laguerre basis, multiplication by $x$ sends $L_j$ to
$-jL_{j-1}+(2j+1)L_j-(j+1)L_{j+1}$.
For $j\ge k$ each returning path of $k$ steps contributes a polynomial in $j$. The leading coefficient of their sum is the constant term of $(2-z-z^{-1})^k$, equal to ${2k\choose k}$ by writing it as $(1-z)^k(1-z^{-1})^k$. The finitely many starting indices $j<k$ do not affect the limit. Thus the moment tends to ${2k\choose k}/(k+1)$.

These are the moments of
$$
 \rho(u)=\frac{1}{2\pi}\sqrt{\frac{4-u}{u}}\,\mathbf1_{(0,4)}(u)
$$
by substituting $u=4\sin^2 t$ and integrating the even powers of sine. For clarity, moment convergence here implies convergence against continuous test functions supported inside $(0,4)$. Approximate such a function by a polynomial on $[0,5]$. For any fixed monomial $u^j$, the limsup of its tail integral over $u>5$ against $\rho_m$ is bounded by $4^{j+l}/5^l$ for each integer $l\ge1$, using the higher moment. It is therefore zero. This proves the test-function assertion without assuming pointwise convergence of the densities.

Use a nonnegative continuous bump of integral one supported near 2 to average $u\rho_m(u)$. First pass to the limit in $m$, then shrink the support. The result is $2\rho(2)=1/\pi$. Consequently $C_m/m\to1/\pi$. [moments.py](moments.py) checks the returning paths, finite traces and a numerical diagonal sample. The argument does not require the sampled diagonal itself to be asymptotically optimal.

## Width count

For any exterior maximizer $r$, comparison with radius 2 forces $r\to\infty$ as $\delta\to0$. Indeed $\|G_s\|^2\le s^2/4$ gives uniform convergence to the reference speed on every fixed disk, and the reference has a strict gap outside the band. Thus $a_r\to0$ and $v_2\to1$.

The time-three angular residual is a sum of at most $N+1$ exponentials. By [pressure contraction](../pressure-rank/bound.md) and the evaluation inequality, its normalized speed error squared at $r$ is at most $8e\delta C_{N+1}$. At an exterior maximum the error magnitude is at least $1-o(1)$. This first forces $N\to\infty$, then $\liminf\delta N_*\ge\pi/(8e)$.

Conversely, for any fixed $h>0$, let $m=\lceil(1+h)\pi/(8e\delta)\rceil$. Then $8e\delta C_m\to1+h$. Use a normalized sum of $m$ or fewer terms with positive evaluation arbitrarily close to $\sqrt{C_m}$. In the [remote construction](witness.md) choose $z'=1-d+\delta^2$ and $\lambda^2=1+\varepsilon-(z')^2-\delta^2$, positive and asymptotic to $\delta$. The limiting remote speed strictly beats $z'$ for small enough $\delta$. Dilation then gives a genuine failure with at most $m+1$ widths. Let $h$ decrease to zero.

## Radius without a count cap

The diagonal response from the [distance calculation](../remote-radius/distance.md) satisfies $K(r,r)\sim\kappa r$ with $\kappa=e\sqrt{2/\pi}$. Hence at any exterior maximum $1-o(1)\le\sqrt{\delta K(r,r)}$. This gives the lower limit $1/\kappa$ for $\delta R_*$.

For the other direction fix $h>0$, set $R=(1+h)/(\kappa\delta)$, and take
$$
 Y=z'b+\lambda L_R/\sqrt{K(R,R)}
$$
with $z',\lambda$ as above. The turn clears its limit. The pressure cross term $2z'\lambda a_R/\sqrt{K(R,R)}$ is exponentially smaller than $\delta^2$, so the pressure bound is strict. At $R$ the speed tends to $\sqrt{1+h}>1$. Through radius 3 it is at most $1+o(1)$ by Cauchy and bounded kernel norms. For $s\ge(1+h)R$ the off-diagonal Gaussian bound in [the witness calculation](../remote-radius/witness.md) tends uniformly to zero, since the exponent is decreasing there and starts at $-h^2R^2/8+O_h(1)$. Approximate in the stronger norm used there, preserving all strict inequalities. There is a finite mixture whose fastest radii are between 3 and $(1+h)R$. Let $h\downarrow0$. This proves the second limit.

The ratio of the two separate optima tends to $8/\sqrt{2\pi}$. Simultaneous attainment by one economical shape is a further question.
