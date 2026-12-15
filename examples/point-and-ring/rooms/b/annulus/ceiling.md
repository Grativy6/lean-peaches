# Work bounds from tests vanishing in the contact region

[Result](README.md) · [Lower construction](attainable.md) · [Measurement comparison](reading.md)

## Radial model and units

Take $q=r^2$, density one, viscosity $1/2$. Write velocity as $(-y,x)f(t,q)/4$. The reference initial value is $f_0=e^{-q/2}$. A tangential body force $-(-y,x)g(t,q)/4$ gives
$$
 f_t=\frac2q (q^2 f_q)_q-g,\qquad
 g=0\ \text{off }[a,b],\qquad a=1.95^2,\quad b=2.05^2 .
$$
Indeed the centrifugal term is balanced by the pressure with $p_q=f^2/32$, as in [the board calculation](../../../total/Coaxial.lean). The viscous angular term is $4f_q+2qf_{qq}$. We assume regular radial solutions with finite energy and the integrations below justified, or directly the weak balance and energy inequality used below. No swirl-breaking angular perturbations or radial velocity enter this reduction.

Set $(v,w)_q=\int_0^\infty qvw\,dq$, $(v,w)=\int_0^\infty vw\,dq$. Kinetic energy in units of $\pi/32$ is $E=(f,f)_q$, initially one. Let $X=2qf_q$. The normalized net work $W$ removed through time $T$ obeys
$$
 W=2\int_0^T(f,g)_q\,dt,\qquad
 E(T)+\int_0^T(X,X)\,dt+W\le1 .
$$
For smooth solutions this is equality by multiplying the equation by $2qf$ and integrating. Passive local drag has $g=\gamma f,\ \gamma\ge0$. The upper bound on net work requires only the support and balance assumptions.

## Test inequality

Take a real function $p(t,q)$ that vanishes throughout the contact interval. Here $p$ is a test function, distinct from the physical pressure. Define
$$
 H(t,q)=\int_0^q x\,p_t(t,x)\,dx,\qquad A_\pm=q p_q\pm H/(2q).
$$
Time differentiation and spatial integration by parts give
$$
 \frac{d}{dt}(f,p)_q=-(X,A_+)-(g,p)_q=-(X,A_+).
$$
The $H$ term follows from $\int f_q H=-\int q f p_t$. For the long-time tests the profile has compact spatial support and $H$ can have a constant tail. These formulas use the vanishing boundary terms at the origin and infinity. The spatial tests are continuous and piecewise smooth, so splitting at their knots gives the same identities.

Let $L=(f_0,p(0))_q$ and $N(t)=(p(t),p(t))_q$. Apply twice the product bound $2xy\le x^2+y^2$, once at shutdown and once on the time integral. Then
$$
 \boxed{W\le 1-2L+N(T)+\int_0^T(A_+,A_+)\,dt.}
$$
[Contact](Contact.lean) checks this implication from the stated integral laws, including the contact-support cancellation. It is a bound on every admissible history. It does not require solving for the actual velocity or picking a drag coefficient.

## A short window

Use $p=f_0\chi$, independent of time. Put $\chi=0$ on $[a,b]$, $\chi=1$ until $a-1/2$ and after $b+1/2$, with linear ramps between. Then
$$
 W\le \int_0^\infty qe^{-q}(1-\chi)^2\,dq+
 T\int_0^\infty q^2e^{-q}(\chi'-\chi/2)^2\,dq .
$$
The two coefficients are about 0.05442395 and 1.68476645. At $T=0.02$ the mechanical upper bound in physical units is 0.008651091. More generally, if the ramp width is $\sqrt T$ as $T\downarrow0$, the first term tends to $\int_a^b qe^{-q}dq$, and the second vanishes because the squared derivative integrates to $O(T^{-1/2})$. The [passive pulse](attainable.md) approaches the same limit.

## One test for every shutdown time

For a decaying test, a second integration by parts gives
$$
 (A_+,A_+)-(A_-,A_-)=2\int p_q H\,dq=-N'(t).
$$
Consequently $\int_T^\infty (A_+,A_+)\,dt=N(T)+\int_T^\infty(A_-,A_-)\,dt$. In particular the full cost $D=\int_0^\infty(A_+,A_+)\,dt$ covers the terminal norm and all earlier comparison costs for **every** $T$. [Lifetime](Lifetime.lean) checks the square identity and the tail implication from its integrated form.

Use $p=\sum_i e^{-\beta_i t}\phi_i(q)$. The six rates are 0.4, 1.5, 5, 20, 120 and 1000. Each function is linear between the rational knots in [certificate.py](certificate.py), zero on $[a,b]$, and zero from 24 onward. The table entries are divided by ten million. Set $G_i(q)=\int_0^q x\phi_i(x)dx$. Direct integration in time gives
$$
 D=\frac{N(0)}2+
 \sum_{i,j}\frac{\int_0^\infty q^2\phi_i'\phi_j'\,dq+
  (\beta_i\beta_j/4)\int_0^\infty G_iG_j/q^2\,dq}{\beta_i+\beta_j}.
$$
The mixed term is $N(0)/2$. Integrating the last spatial integral by parts turns it into $\int(\phi_iG_j+\phi_jG_i)\,dq$. Although this last expression vanishes beyond 24, it includes the contribution of the two constant primitives over $[24,\infty)$.

## Checked numbers

All polynomial quantities in $D$ are rational. Initial pairing $L$ uses endpoint bounds on the exponential. The [arithmetic certificate](../../EVIDENCE.md) gives $L>0.73338897$ and $D<0.73338907$. Thus
$$
 0.9\,(\pi/32)W <0.023558.
$$
The alternative [direct squaring](direct.py) retains the inverse-square terms and explicitly integrates their tails. It agrees on the full cost, and checks the tail identity at six times. A numerical search suggested the profiles. The proof needs only these final coefficients.

The weak identities, their link to the radial PDE and the spatial integrations are the hand part. The Lean proof is conditional on the stated weak identities, integrability and certified numerical inequalities.
