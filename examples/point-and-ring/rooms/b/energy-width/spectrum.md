# A finite number of widths limits the local frequencies

[Physical setup](README.md) · [Count for a prescribed premium](price.md) · [Unlimited energy frontier](../energy-limit/frontier.md)

This hand argument combines the [finite exponential contour](../width-gap/contour.md), the [Laguerre construction](../joint-distance/curve.md) and the [two heat norms](../energy-cost/heat.md) in the **same sequence of initial profiles**. The measurement is the delayed turn, with pressure at time 1. The count and distance work linked above used another turn. Only its exponential approximation tools are needed here.

## The sharp limiting test

Use squared radius $q$, initial angular factor $F_0$, heat evolution $F_t=T_tF_0$, and signed speed $V_F(r)=rF_3(r^2)$. The notation $\|\cdot\|_j$ uses $q^j\,dq$. Write $B$ for the nominal solution and $M$ for its peak speed. As the nonnegative relative allowances $p,d$ shrink put
$$
 z=1-d,\quad \eta=(p+2d-d^2)/128>0,\quad
 x=\eta R/M^2,\qquad y=2\eta E/(\pi M^4).
$$
Here $R$ is an exterior fastest radius, $E=\pi\|F_0\|_1^2/2$ and $m$ counts distinct initial widths. In the following limiting statements $x,y$ also denote their finite positive limits. Set $c=\lim m/R$ when finite. For a budget on $m$, use its ratio to $R$ instead. Define
$$
 d\mu=e^{-12\omega^2}\frac{d\omega}{2\pi},\qquad u=e^{-4\omega^2},\qquad
 C_c(\lambda)=\int_{-c}^{c}\frac{d\mu}{1+\lambda u}.
$$
With $c=\infty$, substitution $\xi=2\omega$ gives the earlier constants.

A necessary inequality for each $\lambda\ge0$ is
$$
 \boxed{1\le(y/x+\lambda x)C_c(\lambda).}
$$
Thus $c=0$ is impossible. These inequalities are also sufficient for the limiting lower boundary with a width budget. Boundary values mean limits of finite flows. We give the two steps separately.

## Necessity · seeing the same local profile at two times

For the residual $H_t=F_t-zB_t$, the pressure and turn give $\|H_1\|_0^2\le\eta$. The [unrestricted bounds](../energy-limit/frontier.md) already show $R\to\infty$, with $x$ bounded above and bounded away from zero for bounded $y$. At fixed ordinary radius the speed converges to nominal, since a time-one $L^2$ error produces a bounded time-three evaluation error there. At the moving radius the nominal speed vanishes. After passing to a fixed sign, the noncentral part must therefore supply at least $M-o(1)$.

With $v=(q-R^2)/R$, define, extended by zero for $v<-R$,
$$
 g_R(v)=\frac R M H_0(R^2+Rv),\qquad
 h_R(v)=\frac R M H_1(R^2+Rv),\qquad w_R(v)=(1+v/R)_+ .
$$
Then
$$
 \|\sqrt{w_R}g_R\|_2^2=\frac{\|H_0\|_1^2}{RM^2}\le y/x+o(1),
 \qquad \|h_R\|_2^2\le x .
$$
The fixed nominal initial norm changes the first scaled expression by $o(1)$. Take weak limits in ordinary $L^2(\mathbb R)$, denoted by $g,h$.

For a fixed local starting coordinate $s$, the heat transition density to $v$ in time $t>0$ is
$$
 D_{R,t}(s,v)=R(R^2+Rv)K_t(R^2+Rs,R^2+Rv).
$$
It is the density of $s+2\sqrt{1+s/R}\,Z_1+|Z|^2/R$ where the four coordinates have independent variance-$t$ centered Gaussian laws. Consequently $D_{R,t}(s,\cdot)/\sqrt{w_R}$ converges against smooth compact tests to the Gaussian density $G_t(\cdot-s)$ of variance $4t$, taking the quotient as zero off the domain. Its squared norm is exactly
$$
 R^3 K_{2t}(R^2+Rs,R^2+Rs)\longrightarrow
 \frac{1}{4\sqrt{\pi t}}=\|G_t\|_2^2.
$$
This follows from symmetry, the semigroup identity and the first [diagonal integral](../energy-cost/heat.md) at radius $\sqrt{R^2+Rs}$. Its dominated limit is valid for every fixed $t>0$. Bounded norms and convergence on a dense test set give weak convergence. The norm identity upgrades it to strong convergence.

Pairing with $\sqrt{w_R}g_R$ therefore gives $h_R(s)\to (G_1*g)(s)$, uniformly bounded on compact sets by the same diagonal estimate. It follows that $h=G_1*g$. The analogous evaluation at $s=0,t=3$ gives $|(G_3*g)(0)|\ge1$.

## Why frequencies beyond $c$ disappear

Put $f_R(t)=\sqrt R\,h_R(R(t-1))$ on the positive half-line. Its ordinary norm stays bounded. It is a sum of at most $m+2$ real decaying exponentials, counting the nominal widths. Use the [three-sided inversion](../width-gap/contour.md) with vertical cutoff $D=(c+\varepsilon)R$ for fixed $\varepsilon>0$. On any fixed compact set of $v$, $t=1+v/R$ has $t-(m+2)/D$ bounded away from zero for large $R$. The two horizontal integrals are uniformly bounded, since the transform on each ray is bounded by
$\|f_R\|_2 e^{(m+2)b/D}/\sqrt{2b}$ at real part $-b$. After dividing by $\sqrt R$ their contribution vanishes on every compact set.

The scaled vertical part is a whole-line function whose Fourier transform vanishes off $[-(c+\varepsilon),c+\varepsilon]$. Its $L^2$ norm is uniformly bounded by Plancherel and the norm-preserving change of variables. The difference from $h_R$ tends to zero against every compact test and is bounded in $L^2$ globally. Hence the vertical parts have weak limit $h$, which belongs to that closed frequency space. Let $\varepsilon\downarrow0$. As $\widehat h=e^{-2\omega^2}\widehat g$, the same cutoff holds for $g$.

With Fourier transform $\widehat g(\omega)=\int g(v)e^{-i\omega v}dv$, Parseval now gives
$$
 1\le\left|\int_{-c}^c e^{-6\omega^2}\widehat g(\omega)\frac{d\omega}{2\pi}\right|^2
 \le(\|g\|_2^2+\lambda\|h\|_2^2)C_c(\lambda).
$$
Weak lower semicontinuity proves the claimed inequality. It holds for either spin sign.

## Sufficiency · put the local shapes back into the permitted class

At fixed $c>0$, the elementary optimum is obtained by
$$
 \widehat g=\frac{e^{-6\omega^2}}{(1+\lambda u)C_c(\lambda)}
 \,\mathbf1_{\{|\omega|<c\}} .
$$
Its signed speed comparison is one. Its two squared norms are
$a_c/C_c^2,\ b_c/C_c^2$, where $a_c=\int(1+\lambda u)^{-2}d\mu$ and $b_c=\int u(1+\lambda u)^{-2}d\mu$ on the same interval. The latter ratio decreases strictly in $\lambda$ by strict Cauchy, from $b_c(0)/C_c(0)^2$ to $1/\int u^{-1}d\mu$. When $x$ lies between those endpoints choose $\lambda$ giving equality, including the endpoint limit. For larger $x$ take zero. Smaller $x$ violates the limiting inequality as $\lambda$ increases. In each feasible case this gives the least required initial squared norm, by equality in Cauchy. With strict resource margins approximate by a real even smooth transform compactly supported inside $(-c,c)$ and increase the amplitude slightly to beat one. Boundary choices follow by arbitrarily small increases in band or resources and diagonal selection.

Here are details ensuring the width count survives at **time zero**. For such a fixed smooth transform, $m_0/R\to c$, approximate the whole-line function
$f_R(t)=\sqrt R\,g(R(t-1))$ on $t>0$ by the first $m_0$ ordinary Laguerre functions
$\psi_j(t)=\sqrt{2m_0}e^{-m_0 t}L_j(2m_0t)$.
The [earlier Fourier argument](../joint-distance/curve.md) applies to this smooth amplitude. Under $\omega=m_0\tan(\theta/2)$ the coefficient integrand has phase $j\theta-m_0\tan(\theta/2)$, with smooth amplitude of uniformly bounded derivatives supported strictly within $|\theta|<\pi/2$. The factor $\sqrt{m_0/R}$ is bounded. For $j\ge m_0$ repeated integration by parts gives $O_K((m_0+j)^{-K})$ for every fixed $K$. Use the full-line transform of $f_R$ for the calculation since each basis vector is zero on the negative half-line.

These functions are complete on $t>0$ by the polynomial and Laplace transform argument of [the finite construction](ceiling.md), now with weight one in the sense of ordinary $dt$. The recurrence
$$
 sL_j=(2j+1)L_j-(j+1)L_{j+1}-j L_{j-1}
$$
gives $\|\sqrt t\psi_j\|_2^2=(2j+1)/(2m_0)$ by orthogonality. Both the recurrence and orthogonality follow from $\sum L_j(s)z^j=(1-z)^{-1}e^{-sz/(1-z)}$ by differentiation and integration of a product. Summing the coefficient bounds in both norms makes the omitted series $o(1)$ in $L^2(dt)$ and $L^2(t\,dt)$. For each fixed $m_0$ convert the polynomial variable by $(1-e^{-\epsilon t})/\epsilon$ as before, to error $o(1)$ in both norms. This uses at most $m_0$ positive rates.

Returning to $q=R^2 t$, use these approximants times $M/R^{3/2}$ as initial additions. Their scaled versions converge to $g$ in ordinary $L^2$ and after multiplication by $\sqrt{w_R}$. Here the rapidly decreasing target controls the domain cutoff and the extra weight. The heat maps in the scaled variable are contractions in ordinary $L^2$. The kernel has row mass one and column mass $1-e^{-q/(2t)}\le1$ in the original squared-radius coordinate, by integrating the positive heat series. Apply Cauchy in each row and integrate. To see strong convergence of the rescaled maps on a fixed compact continuous function, first use the transition formula on bounded sets. Outside a large bounded set the same row Cauchy estimate controls the squared norm by the input squared against the remaining column masses. These tails become small because total column mass is at most one and the bounded-window masses converge to the Gaussian ones. For instance integrate over the starting coordinate first using $w_R(s)D_{R,t}(s,v)=w_R(v)D_{R,t}(v,s)$ on compact windows. Density and contraction give strong convergence for all $L^2$ inputs.

Hence the added time-one squared norm divided by $M^2/R$ tends to $\|G_1*g\|^2$. Its turn is $o(R^{-1/2})$, by localization away from the fixed central test. Project the turn out using $16B_0$, and add $zB_0$. This costs at most the two nominal widths. The initial energy has the required scaled limit and the pressure constraint follows from the norm bound. If exact endpoint pressure is wanted, normalize an active residual or fill unused squared norm with a fixed zero-turn central vector. Its coefficient is $O(\sqrt\eta)$ by continuity of the quadratic norm equation. For a strict pressure margin use this second option. At most a constant number of additional widths is needed.

The signed speed now beats the nominal maximum by a fixed margin at the chosen $R$. On every fixed disk it converges to nominal. All maximizing radii have ratio to $R$ tending to one. Indeed for $r/R\to\infty$ use the initial evaluation norm $O(1/\sqrt r)$. For $r/R\to0$ with $r\to\infty$, use the residual time-one evaluation norm $O(\sqrt r)$. At any other fixed limiting ratio different from one, the initial weighted mass of the added profile is localized at $R$ and the evaluation vector at $r$. Their normalized inner product tends to zero by the [Gaussian tail](../energy-cost/heat.md). These arguments concern absolute speed, so a distant reverse spin is covered too.
