# Why the contact implies the band

[Reader](reach.md) · [Outward interval check](geometry.py) · [Independent quadrature](direct.py) · [Conditional Lean step](Location.lean)

Suppose the loaded field has $E_W(F_1/s)\le\pi/128$, where $s>0$, $W(q)=(1+q/R^2)^{-1/2}$, $R\ge200$, or $W=1$. Between times 1 and 3 only the ring acts, with integrated maximum rate at most .01. At some $c\in[1.75,1.76]$, $q\in[1.95^2,2.05^2]$, the **loaded** angular magnitude exceeds $.969sB(c,q)$. We prove that speed at 2 beats every speed outside the open band, even if the spin direction changes between points.

## Free heat vectors

Use the real Hilbert space with measure $y\,dy$ for squared radius $y$. Its initial vector $X(y)=8\sqrt{W(y)} F(1,y)/s$ has norm at most one. Define
$$
 P(x)=\sum_{j\ge0}\frac{x^j}{j!(j+1)!},\qquad
 K_d(q,y)=\frac{e^{-(q+y)/(2d)}}{4d^2}P(qy/(4d^2)).
$$
This is the free radial heat kernel in the [four auxiliary dimensions](reach.md). In polar coordinates the spherical average of $e^{2\sqrt{x}\,t}$ against $(2/\pi)\sqrt{1-t^2}\,dt$ on $[-1,1]$ equals $P(x)$. Odd moments vanish and integration by parts gives the even moments $(2j)!/(4^j j!(j+1)!)$. Thus $K$ is symmetric and the heat semigroup composes it by addition of times.

Write $w=r^2/8,\ b_0=1/2$ and put
$$
 L(y)=\frac{K_{c-1}(q,y)}{8B(c,q)},\qquad
 A_w(y)=8\sqrt w\,K_2(8w,y),\qquad T'=T/\sqrt W .
$$
Then $\langle L',X\rangle$ is the free continuation from time 1 in contact units $sB(c,q)$. The signed terminal speed of that free continuation in units $s\sqrt8/64$ is $\langle A'_w,X\rangle$. The prime denotes a change of weight.

With $p=(3-c)/(1+c),\ k=2q/(1+c)^2,\ z=q/(4(c-1))$, the semigroup gives the unweighted products
$$
 \begin{aligned}
 N&=\|L\|^2=e^{-2pz}P(z^2)/(1-p^2)^2,\\
 U(w)&=\langle L,A_w\rangle=\sqrt w\,e^{-(1+p)w}P(kw),\\
 V(b,w)&=\langle A_b,A_w\rangle=\sqrt{bw}\,e^{-b-w}P(bw).
 \end{aligned}
$$
They agree with the [earlier moment formulas](../outer/lower.md) without assuming that the first brake leaves a finite mixture.

## The cost of weakening the brake at large radius

For any scalar multiple $T$ of $K_d(q,\cdot)$,
$$
 \|\sqrt y\,T\|^2\le(q+2d)\|T\|^2.
$$
To see this, average a four-dimensional Gaussian density over starting points on the sphere of radius $\sqrt q$. The result at a spatial point of squared radius $y$ is $K_d(q,y)/\pi^2$. Square this average using two independent starting points. Each product of densities is a positive multiple of a Gaussian with mean their midpoint and covariance $(d/2)\mathrm{Id}$, by completing the square. Its mean squared radius is at most $q+2d$. Integration of the positive mixture gives the bound.

For any $T$, $\|T'\|^2\le\|T\|^2+\|\sqrt y\,T\|^2/(2R^2)$. The checker bounds $N<1.054$ on 192 boxes. Since $q+2(c-1)<5.73$, we have $\|L'\|<1.03$ and $\|\sqrt y\,L\|<2.5$.

For $p_j=e^{-w}w^j/j!$, $V(w,w)=\sum p_jp_{j+1}$. The adjacent products are included in the product of the even and odd sums, at most $1/4$. For $0\le w\le16$ we get
$$
 \|A'_w\|^2\le\tfrac14(1+132/(2R^2)),\quad
 \|\sqrt y\,A_w\|<5.745,\quad
 \|\sqrt y\,A_{b_0}\|<1.415.
$$

For $w\ge16$, the spherical integral above and $\sqrt{1-t^2}\le\sqrt{2(1-t)}$ imply
$$
 V(w,w)\le \frac{2\sqrt2 w}{\pi}\int_0^\infty e^{-2wv}\sqrt v\,dv
 =\frac{1}{2\sqrt{\pi w}}.
$$
Now use $1/W\le1+\sqrt y/R$ and Cauchy on the first moment of radius. This gives
$\|A'_w\|^2\le V(w,w)(1+\sqrt{8w+4}/R)\le .29(1/4+3/R)<.08$.
Here and in the preceding bounds $1/R=0$ covers constant weight.

## Compare both signs against radius 2

The [loaded versus free comparison](reach.md) applied to $|X|$ costs at most $(1-e^{-.01})\|L'\|<.0103$ at the contact, and at most $(1-e^{-.01})\|A'_w\|<.005$ at **every** terminal point. Choose one overall sign for the field so the free contact is positive. Then $\langle L',X\rangle>.958$. Signed speed comparisons below use this same convention everywhere.

For each $\sigma=\pm1$ take $Q=A_{b_0}-\sigma A_w$. It suffices to find $\lambda>0$ with
$$
 \|L'-\lambda Q'\|<.958-.01\lambda .
$$
Indeed Cauchy gives $\langle Q',X\rangle>.01$, enough for the two terminal perturbations of at most .005 each. Testing both signs makes the loaded signed value at 2 strictly greater than the absolute loaded speed at the proposed exterior radius.

- On $[0,1/8]\cup[9/8,16]$ take $\lambda=2$ for the positive sign and $1$ for the negative. The moment norm of $L-\lambda Q$ is below $2.5+2(1.415+5.745)<17$. Thus a sufficient squared bound is
$$
 1.054+\frac{17^2}{2\cdot200^2}
 -2\lambda(U(b_0)-\sigma U(w))
 +\lambda^2(V(b_0,b_0)+V(w,w)-2\sigma V(b_0,w))
 <(.958-.01\lambda)^2 .
$$
  [geometry.py](geometry.py) checks this on 30 contact boxes crossed with 6 inner and 143 outer intervals, both signs. It bisects the closed ranges until the strict tests pass. The [integer interval arithmetic](../outer/arith.py) encloses all series tails, roots and exponentials. These are covering intervals, with no interpolation from the numerical example.
- For $w\ge16$ use $\lambda=1$ for both. All contact boxes have $U(b_0)>.43$. Apply the same weight correction to $L-A_{b_0}$ and then the triangle inequality. The upper bound
$$
 \sqrt{1.054-2(.43)+V(b_0,b_0)+17^2/80000}+\sqrt{.29(1/4+3/200)}
 <.915<.948
$$
  covers the entire tail.

Continuity on $[1,3]$ gives a maximum there. Since radius 2 defeats both endpoints and everything beyond, the maximum is global and every maximizing radius is in $(1,3)$. This proves a location interval. It leaves the exact radius and uniqueness undetermined.
