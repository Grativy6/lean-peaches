# Why 750,000 widths cannot suffice at the displayed energy

[Summary](README.md) · [Outward arithmetic](floor_check.py) · [Results](../../EVIDENCE.md) · [Conditional algebra in Lean](WidthCost.lean)

Suppose a finite signed mixture with at most 750,000 distinct positive starting widths obeys the one-ppm pressure and delayed-turn inequalities and has a fastest radius outside $(1,3)$ at time 3, with initial energy at most 23,763.94. We derive incompatible lower and upper bounds on the **same** real integral.

## 1. Near the energy limit, the profile must be close to a particular shape

Apply [the two-slice calculation](../energy-cost/lower.md) with cap $E_0=23763.94$. Its preliminary exclusions, valid through 23,764, put a competing radius $R$ between 700,000 and 745,000. We use the same small correction $Q$ of 12 fixed widths and write $U=F_0-Q$. The inner witness is still the speed at $s=2.92588$. Keep the notation of that calculation,
$$
 A=2(E_0-0.2947)/\pi,\quad b^2=A/\eta,\quad
 D=2A+800^2/b^2,\quad h=b/R,\quad
 p_0=zV_B(s)-0.245\cdot800/b^2-10^{-29}.
$$
In particular $0<p_0<0.041$. For a competing sign $\sigma$, its dual comparison reads
$$
 \|U\|_1^2+b^2\|W\|_0^2\le D,\qquad
 p_0\le\langle \sigma X,U\rangle_1+\langle \sigma yY-g,W\rangle_0 .
$$
Here $W=F_1-zB_1+C/b^2$ with the same central correction $C$, $g$ is the near-speed test projected off the turn, and $y$ denotes squared radius. On each panel in $h$, put $\ell=(\text{midpoint})^2$ and take $v_i$ to be the coefficients of $\ell$ times the [degree-ten polynomial](ceiling.md) at that $\ell$. Thus $Y=\sum v_i L_{4+2i,R}$ and $X=L_{3,R}-\sum v_i L_{5+2i,R}$.

Let $a,c$ bound $R\|X\|_1^2,\ \|yY\|_0^2/R$ as in the earlier calculation and put
$$
 J=b p_0^2/D-(0.059417+10^{-30})/b.
$$
Complete the two squares using multiplier $p_0/D$ and discard the second nonnegative square. [residual](WidthCost.lean) checks this step. Using the same near/far cross-term bounds gives
$$
 R\|X-\sigma(p_0/D)U\|_1^2
 \le\frac{ha+c/h-J}{h}.
$$
The 20-panel calculation checks both endpoints of each convex bound $ha+c/h$. The first and last eight panels force $1.099<h<1.100$, hence $730000<R<732000$. The four remaining panels give $ha+c/h<0.044199476$, while $J>0.0441994720251$. On them $|v_0|<1.3$ and $1+\sum|v_i|<40$.

For $u=(y-R^2)/R\ge-R$, put $w(u)=1+u/R$ and
$$
 X_R(u)=R^2 X(R^2+Ru),\qquad
 U_R(u)=\sigma(p_0/D)R^2 U(R^2+Ru).
$$
Changing variables gives $\|X_R-U_R\|_{L^2(w\,du)}<0.000061$, and $\|U_R\|_{L^2(w\,du)}\le p_0\sqrt{R/D}<1$.

## 2. A tone that must be present

Use the real test
$$
 \phi(u)=e^{-u^2/(2s_0^2)}\cos(\omega u),\qquad
 s_0=180,\quad \omega=1.08 .
$$
The weighted norm squared is below 160. On the full line the odd term integrates to zero and the integral is $\sqrt{\pi}s_0(1+e^{-s_0^2\omega^2})/2$. Omitting $u<-R$ changes it by less than $10^{-20}$, by the Gaussian tail bound below.

The weighted pairing with $R^2 L_{t,R}(R^2+Ru)$ is exactly $\mathbb E\phi((|R e_1+Z|^2-R^2)/R)$ for four independent normal coordinates of variance $t$. The characteristic function, by completing the square, is
$$
 (1-i d)^{-2}\exp[-q/(1-i d)],\quad
 d=2t\xi/R,\qquad q=2t\xi^2.
$$
To integrate the test, average the real part over a normal frequency $\xi$ of mean $\omega$ and standard deviation $1/s_0$. On $|\xi|\le2$ its difference from $e^{-q}$ in real part is bounded by
$$
 d^2 e^{-q/(1+d^2)}
 \left[1+q+(2+q)^2/2\right]\le 13d^2 .
$$
Indeed the amplitude is $e^{-q/(1+d^2)}/(1+d^2)$, and the phase has magnitude at most $(2+q)|d|$. Use $1-\cos t\le t^2/2$, $d^2<1$ and the exponential series to bound $(3+3q+q^2/2)e^{-q/2}$. Outside that frequency range the integrated error is below $10^{-20}$ by the ordinary Gaussian tail. Each time $t\le25$ therefore has absolute error below $13(100/730000)^2+10^{-20}$.

The leading integral is
$$
 B_t=(1+4t/s_0^2)^{-1/2}
 \exp[-2t\omega^2/(1+4t/s_0^2)] .
$$
It decreases with $t$. The combination for $X_R$ contributes at least $B_3-1.3B_5-40 B_7$ minus 40 times the individual error. The result exceeds $0.00087$. Replacing $X_R$ by $U_R$ costs less than $0.000772$ by Cauchy. Consequently
$$
 I=\int_{-R}^{\infty} w(u) \phi(u) U_R(u)\,du>0.00009 .
$$

## 3. The same tone must be absent to that accuracy

Only here use the width cap. Set
$$
 \alpha=0.001,\quad \beta=1.04,\quad L=2400,\quad
 f(x)=\sqrt R\,U_R(R(x+\alpha-1)),\quad x\ge0.
$$
This is a real sum of at most $m=750012$ decaying exponentials including the correction. Its ordinary $L^2$ norm squared is at most $p_0^2R/(\alpha D)<49$. The shift avoids the zero of the energy weight. On $|u|\le L$ the argument $x=1-\alpha+u/R$ satisfies
$$
 x-m/(\beta R)\ge d_0=1-\alpha-(L+m/\beta)/730000>0.007 .
$$

Use the [three-sided Laplace inversion](../width-gap/contour.md) with vertical frequencies $|\nu|\le\beta R$ and horizontal rays $-v\pm i\beta R$, $v\ge0$. For the Laplace transform $\widehat f$, Plancherel gives vertical squared integral at most $49$ with measure $d\nu/(2\pi)$. On either ray,
$$
 |\widehat f(-v\pm i\beta R)|\le
 7\frac{\exp(mv/(\beta R))}{\sqrt{2v}} .
$$
This is the diagonal of the telescoping rational kernel in the linked proof, using the product bound there. The estimates hold for arbitrarily close rates. Duplicate widths are first combined.

For the vertical segment and $0\le v\le10000$ on the rays, the needed central integral is
$$
 \int_{-L}^L w(u)\phi(u)e^{(-v+i\nu)u/R}\,du .
$$
Its absolute value is below $7\cdot10^{-8}$. On the full line, split the cosine into its two exponentials and use the exact Gaussian integral and first moment. Since $|\nu|/R\le\beta$, an upper bound is
$$
 \sqrt{2\pi}s_0\left[1+\frac{s_0^2}{R}(\omega+\beta+10000/R)\right]
 \exp\!\left[\frac{s_0^2}{2}\left((10000/R)^2-(\omega-\beta)^2\right)\right].
$$
Beyond $L$ the exponent $-u^2/(2s_0^2)+10000|u|/R$ is below $-55-\ell(|u|-L)$, with $\ell=L/s_0^2-10000/730000>0$. Both tails together cost at most $2e^{-55}[(1+L/R)/\ell+1/(R\ell^2)]$. The [arithmetic](floor_check.py) checks their sum with the full integral. For the original pairing outside $[-L,L]$, Cauchy costs below $10^{-9}$. Indeed the same tail argument for $e^{-u^2/s_0^2}$ uses exponent at most $-120$ at the cut and slope $2L/s_0^2$.

Including the factor $1/\sqrt R$ to recover $U_R$, the vertical part of $I$ is bounded by $7\sqrt{\beta/\pi}\cdot7\cdot10^{-8}$. For the short parts of both rays use the preceding transform bound and integrate $e^{-d_0v}/\sqrt{2v}$. On the rest keep the worst $u$ in the damping and bound the Gaussian integral by $3s_0$. Both rays together cost at most
$$
 \frac7{\pi\sqrt R}
 \left[\sqrt{\frac{\pi}{2d_0}}\,7\cdot10^{-8}
       +3s_0\,\frac{e^{-60}}{d_0}\right].
$$
The damping is positive, justifying interchange of the central and ray integrals. The full sum including the tails is below $10^{-6}$. This contradicts the lower value of $I$.

Neither test assumes all coefficients have the same sign. Lean checks the conditional defect and final contradiction. The transform arguments and the numerical comparisons have separate written and computational checks.
