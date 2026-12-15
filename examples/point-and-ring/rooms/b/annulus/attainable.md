# A brake that stays inside the ring

[Overview](README.md) · [Upper bounds](ceiling.md) · [Checks](MAP.md)

Use the normalized equation and $a,b$ in [the ceiling proof](ceiling.md). Let
$$
 B(t,q)=(1+t)^{-2}e^{-q/[2(1+t)]}
$$
be the unbraked angular profile in these units. The operator $4\partial_q+2q\partial_{qq}$ is the radial heat operator $\tfrac12\Delta$ in **four** auxiliary dimensions with $q=r^2$. This is a calculation on the scalar function. The physical flow still lives in the plane.

Write $S_t$ for convolution with $(2\pi t)^{-2}\exp(-|x|^2/(2t))$ in those four dimensions. It preserves nonnegativity, and Gaussian convolution gives $S_{t-s}B(s)=B(t)$. For a prescribed smooth radial removal $g$ supported in the ring, put
$$
 f(t)=B(t)-\int_0^t S_{t-s}g(s)\,ds .
$$
Differentiation of the kernel representation, using $S_0$ as the identity, gives the forced equation. Where $g>0$, we show $f>0$. Hence $\gamma=g/f$ there, extended by zero off the load, describes a bounded passive drag with the exhibited response. Nonnegative initial data stay nonnegative by comparison. This gives an idealized mathematical load. The coefficients come from the model.

## A short pulse approaches the instantaneous limit

Choose a smooth spatial cutoff $0\le\chi\le1$ supported inside $(a,b)$, equal to 1 on $[a+\epsilon,b-\epsilon]$. Choose a nondecreasing smooth dose $A$ starting at 0, constant after $T$, with $A(T)=\alpha<1$. Set $g=A'\chi B$. The positive kernel gives $f(t)\ge(1-A(t))B(t)$. Therefore
$$
 W\ge\frac{2\alpha-\alpha^2}{(1+T)^4}
       \int_{a+\epsilon}^{b-\epsilon} q e^{-q}\,dq.
$$
Indeed $B(t,q)\ge B(0,q)/(1+T)^2$ on the pulse and $\int_0^T 2A'(1-A)dt=2\alpha-\alpha^2$. Taking $\epsilon\downarrow0,\ \alpha\uparrow1$ as $T\downarrow0$ proves the lower half of the exact short-time limit, with a finite coefficient for every individual pulse. A fixed uniform force ceiling would change the limit. At $T=0.02,\epsilon=0.001,\alpha=0.99$, the stored work at 90% exceeds 0.00238.

## A larger guaranteed yield by time 1

Keep $\epsilon=0.001$. Use $g(t,q)=0.45\,\xi(t)\chi(q)/\sqrt{t+0.0001}$. The smooth factor $\xi$ is 1 through 0.99, drops to 0 by 1, and stays between 0 and 1. For example, on the transition use $b(1-s)/(b(s)+b(1-s))$, with $s=100(t-0.99)$ and $b(s)=e^{-1/s}$ for $s>0$, zero otherwise. The same step function gives the two spatial transitions inside the contact region.

To bound the depletion, let $u(t,r)=S_t\chi(r^2)$ and $w=r^{3/2}u$. Direct differentiation gives
$$
 w_t=\tfrac12 w_{rr}-\frac{3}{8r^2}w .
$$
The nonnegative $w$ is bounded above by the ordinary whole-line heat evolution of $r^{3/2}\chi(r^2)$ extended by zero on the negative half-line. One can see this by subtracting that solution. The difference starts at zero, is nonpositive at zero radius, vanishes at infinity and satisfies the heat inequality on the open half-line. Subtracting a positive multiple of time excludes a positive interior maximum, then let the multiple decrease to zero.

For $r$ inside the contact interval $[r_-,r_+]=[1.95,2.05]$,
$$
 u(t,r)\le
 \frac{\int_{r_-}^{r_+} y^{3/2}\,dy}{r_-^{3/2}\sqrt{2\pi t}}
 \le\frac{C}{\sqrt t},\quad
 C=\frac{1+(41/39)^{3/2}}{20\sqrt{2\pi}}.
$$
The second inequality is the trapezoid upper bound for a convex function. Thus the full angular depletion on the support is at most
$$
 0.45 C\int_0^t \frac{ds}{\sqrt{s(t-s)}}=0.45\pi C<0.059 .
$$
The integral follows by $s=t\sin^2\theta$. For $0\le t\le1$, the unbraked profile there is at least $B(t,b)>0.087$. Its minimum in time occurs at an endpoint since its derivative changes from positive to negative at most once. In particular $f>0.028$ where the force acts. The coefficient $\gamma$ is bounded by $45/0.028$.

For the work lower bound integrate just the inner plateau through time 0.99. Write $m=\int_{a+\epsilon}^{b-\epsilon}q\,dq$ and $\bar q=m^{-1}\int_{a+\epsilon}^{b-\epsilon}q^2\,dq$. Convexity of $B$ in $q$ bounds its weighted mean below by $B(t,\bar q)$. It follows that
$$
 W\ge0.9m\int_0^{0.99}\frac{B(t,\bar q)-0.45\pi C}{\sqrt{t+0.0001}}\,dt .
$$
Here $0.9=2(0.45)$ is from the work formula, before any conversion loss. [passive.py](passive.py) divides the interval into 64 pieces, uses the smaller endpoint value of $B$ on each and integrates the weight exactly. The mechanical work exceeds 0.01782 in physical units. After 90% conversion the stored work exceeds 0.01604. These are certified lower estimates for this prescription. No optimality of the prescription is claimed.
