# The cost of approaching both limits with one swirl

[The finite result](README.md) · [Separate limits](../width-gap/limits.md) · [Seven checked points](curve.py)

Let $\delta=\varepsilon+2d$ with $\varepsilon,d\ge0$ the fractional pressure excess and turn shortfall. Consider $\delta\downarrow0$. The separate leading scales are
$$
 R_0=\sqrt{\pi/2}/(e\delta),\qquad N_0=\pi/(8e\delta).
$$
Suppose an exterior fastest radius is $r$, with an upper bound $N$ on the number of widths. For finite positive limits $u=\lim r/R_0,\ v=\lim N/N_0$, the exact limiting feasibility condition is
$$
 \boxed{\quad \int_0^v \exp[-\pi x^2/(4u^2)]\,dx\ \ge\ 1 .\quad}
$$
Necessity holds along any such sequence. Every pair satisfying the strict inequality is achievable. Boundary pairs are limits of achievable pairs, with no assertion that equality works at a specified finite precision.

At $u=v=1$ the integral is about .78990859. If each factor must be at most $a$, the largest integral occurs at $u=v=a$. Its value is $a$ times that at $(1,1)$. The least common factor in the limit is therefore about **1.26596926**. This refers to upper limits on the two resources. It is independent of how $\delta$ is split.

## 1. The joint evaluation problem

At ordinary radius $r$ write $T_r=|r e_1+Z|^2/r^2$ as in [the finite comparison](finite.md), with $Z$ Gaussian of variance 2 in each of four dimensions. For real decaying exponential sums $f$ on $[0,\infty)$ with at most $m$ terms and unit $L^2$ norm, let
$$
 A(m,r)=\sup_f |\mathbb E f(T_r)|^2 .
$$
For fixed $0<c<\infty$ and $m/r\to c$, we prove
$$
 \lim_{r\to\infty}\frac{A(m,r)}r=\frac{1}{2\pi}\int_{-c}^c e^{-8t^2}\,dt
 =\frac{\operatorname{erf}(\sqrt8\,c)}{4\sqrt{2\pi}} .
$$
Here $\operatorname{erf}(x)=(2/\sqrt\pi)\int_0^x e^{-s^2}ds$. The lower examples can use rates strictly below $r^2/2$, making them admissible physical time-one shapes after rescaling.

### Upper bound

Take $q=m^{-1/4}$, keep $T_r\ge1-q$, and use the contour with $B=m/(1-2q)$ for sufficiently large $m$. The discarded probability is at most $e^{-r^2q^2/16}$ by the [same normal bound](finite.md). Its contribution to the norm of the evaluation is at most $r e^{-r^2q^2/32}/2$ by $k_r\le1/4$. The retained transform has ray exponents $1-q$ and $q$. The mixed term and horizontal term together are $O(q^{-1}\log m)=o(r)$ by [the integral estimates](../width-gap/contour.md). The vertical estimate is at most
$$
 \frac1{2\pi}\int_{-B}^B|M_r(i\omega)|^2\,d\omega+o(r).
$$
Indeed removing the discarded event changes the transform uniformly by at most its probability. Set $\omega=rt$. The exact modulus in [finite.md](finite.md) converges to $e^{-8t^2}$ after squaring, and $B/r\to c$. This proves the upper limit.

### Lower bound by concentrating a finite expansion

Use Fourier transform $\widehat f(\omega)=\int_{\mathbb R}f(x)e^{-i\omega x}\,dx$, extending half-line functions by zero. Fourier norm uses $d\omega/(2\pi)$. Temporarily permit the first $m$ orthonormal Laguerre functions
$$
 \psi_j(x)=\sqrt{2m}\,e^{-mx}L_j^{\rm pol}(2mx),\qquad 0\le j<m.
$$
Direct integration of the generating function gives
$$
 \widehat\psi_j(\omega)=\frac{\sqrt{2m}}{m+i\omega}
          \left(\frac{i\omega-m}{i\omega+m}\right)^j .
$$
Choose a real even smooth cutoff $0\le\chi\le1$, compactly supported in $(-1,1)$ and positive on a neighborhood of zero. Define the auxiliary whole-line function $H$ by
$$
 \widehat H(\omega)=e^{-i\omega}e^{-4(\omega/r)^2}\chi(\omega/m).
$$
Its leading oscillation centers the profile at $x=1$. We show that the above span approximates $H$ to $o(\sqrt m)$ in norm.

Set $\omega=m\tan(\theta/2)$ for $-\pi<\theta<\pi$. The norm-preserving change of variables multiplies a transform by $\sqrt{m/2}\sec(\theta/2)$ and uses $d\theta/(2\pi)$. After a common phase $e^{i\theta/2}$, the Laguerre functions become $(-1)^j e^{-ij\theta}$. The transformed $H$ has the form
$$
 \sqrt m\,a_m(\theta)e^{-im\tan(\theta/2)}
$$
where $a_m$ includes the common phase and the cutoff. These amplitudes have support in a fixed compact subset of $(-\pi/2,\pi/2)$, with bounded derivatives of each fixed order uniformly as $m/r\to c$.

In the coefficient with index $j$, the phase derivative is
$j-(m/2)\sec^2(\theta/2)$.
For $j<0$ or $j\ge m$ its absolute value on the support is at least a positive constant times $m+|j|$. This follows from the strict cutoff inside $|\tan(\theta/2)|<1$. Integrate by parts twice, each time differentiating the amplitude divided by the phase derivative. The next two phase derivatives are $O(m)$, with zero boundary terms. The coefficient is $O(\sqrt m/(m+|j|)^2)$. Their squared sum is $O(m^{-2})$. Parseval gives the claimed approximation by the first $m$ functions. All coefficients of the real projection are real.

Let $\rho_r$ be the density of $T_r$, so $\widehat\rho_r(\omega)=M_r(-i\omega)$ and $\|\rho_r\|^2=K(r,r)/(8e)=O(r)$. On bounded $t$-intervals
$$
 e^{irt}\widehat\rho_r(rt)\longrightarrow e^{-4t^2}
$$
by the explicit transform. Consequently
$$
 \frac{\langle H,\rho_r\rangle}{r}\to
 J_1,\qquad \frac{\|H\|^2}{r}\to J_2,\qquad
 J_j=\frac{1}{2\pi}\int_{-c}^c e^{-8t^2}\chi(t/c)^j\,dt.
$$
The projection error is negligible in both limits. A normalized projection therefore attains squared evaluation divided by $r$ tending to $J_1^2/J_2$. Taking smooth cutoffs approaching one inside the open interval gives the claimed lower limit.

For each $m$ the projected polynomial times exponential can be approximated arbitrarily well in norm by [at most $m$ exponentials](../width-gap/witness.md) of rates $m+j\eta$. Make the error after normalization $o(1)$, with $m+(m-1)\eta<r^2/2$. Since $\|\rho_r\|=O(\sqrt r)$, the normalized limit is unchanged. No uniform bound on the coefficients is required.

## 2. Transport to a fastest radius

For an escaping sequence, the pressure residual $Y-b$ has squared norm at most $\delta$ and uses at most $m=N+1$ rates. By the unitary change to $T_r$, the absolute difference of normalized signed speeds at $r$ is at most $\sqrt{8e\delta A(m,r)}$. The same error at radius 2 tends to zero and $a_r\to0$, so $8e\delta A(m,r)\ge1-o(1)$. With $\delta r\to u/\kappa,\ \kappa=e\sqrt{2/\pi}$ and $m/r\to\sqrt{\pi/32}\,v/u$, this is exactly the stated integral inequality.

For strict feasibility choose $r\sim uR_0,\ m\sim vN_0$ with one more term reserved for the reference. Fix a cutoff sufficiently close to one that the strict inequality survives. Use the normalized approximants $f$ above with positive evaluation. In the original squared-radius variable put
$$
 G(y)=f(y/r^2)/r,\qquad b_0=1-d,\qquad
 Y=b_0 b+\sqrt{\delta-d^2}\,(G-\langle G,b\rangle b).
$$
The normalized turn equals $b_0$, and pressure is at most $1+\varepsilon$. All rates are admissible. The subtraction changes the remote speed by at most $\sqrt\delta\,a_r$. The speed at $r$ beats 1 by a fixed positive amount for all sufficiently small $\delta$.

### Ensure that the maximum is actually near $r$

For fixed cutoff, $H(x)$ is $m$ times a rapidly decaying function of $m(x-1)$ with uniform decay bounds, by repeated integration by parts in the Fourier integral after $\omega=mt$. Thus for every fixed $\eta>0$ the unit approximants have $L^2$ norm $o(1)$ off $|x-1|<\eta$. This statement passes through both approximations by the norm estimates above.

Fix $0<h<1$. Through $s\le(1-h)r$, split $G$ at $y=(1-h/2)^2r^2$. The lower part has norm $o(1)$, and $\sup_{s\le r}\|L_s\|=O(\sqrt r)$ by the [diagonal bound](../remote-radius/distance.md) and continuity on a fixed disk. The upper part contributes exponentially little since the heat increment must have length at least $hr/2$. Use $k_s\le1/4$ and the Gaussian tail. After multiplication by $\sqrt{\delta-d^2}$, the error beyond the reference is $o(1)$ uniformly throughout this inner disk.

For $s\ge(1+h)r$ put $Y_0=(1+h/2)^2 r^2$, $b_1=(1+3h/4)^2/(1+h)^2<1$. Below $y=b_1s^2$ use the exponentially small heat probability again. Above it $y-Y_0\ge c_hs^2$ for a fixed $c_h>0$. The [shift bound](../pressure-rank/bound.md) on $G(Y_0+\cdot)$ gives
$$
 s|G(y)|\le\sqrt{m/c_h}\,\|G\|_{L^2(Y_0,\infty)}=\sqrt m\,o(1).
$$
The normalized speed on that outer region tends uniformly to zero since $\delta m=O(1)$. Both estimates concern absolute speed and allow reversed spin. All fastest radii therefore have ratio to $r$ tending to one. This closes the return from a high reading at one point to an actual exterior maximum at the intended scale.

Finally, approximate a boundary pair by strict pairs and use a diagonal sequence of decreasing tolerances to obtain the boundary in the limit. The integral is strictly increasing in each positive argument. It equals $u\operatorname{erf}(\sqrt\pi v/(2u))$. No finite-precision conclusion is drawn by rounding this curve.
