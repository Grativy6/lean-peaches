# Which clock minimizes the energy discrepancy?

[Overview](README.md) · [Fastest-radius objective](radius.md) · [Checks](MAP.md)

## From physical widths to moments

Let $F(t,q)=\sum_i C_i(a_i+2t)^{-2}\exp[-q/(a_i+2t)]$ be the board's angular speed, with positive initial widths, real coefficients and $q$ the squared radius. The reference $B$ has $a=2,C=1$. Take energy at $s\ge0$ and read vertical velocity at opposite horizontal positions $\pm\sqrt q$ at $c>s$. Dividing their difference by $2\sqrt q$ gives $F(c,q)$. For a true center derivative use $q=0$.

Write $u_i=a_i+2s,\ u=2+2s,\ d=2(c-s)>0$. Set
$$
 x_i=\frac{u_i-d}{u_i+d},\qquad
 m_n=\sum_i \frac{C_i}{(u_i+d)^2}x_i^n,\qquad z=\frac{q}{2d}.
$$
Since $|x_i|<1$, the following series converge. [MomentFrame](MomentFrame.lean) checks them directly against Work's [kinetic energy pairing](../../../total/MixedEnergy.lean) and the physical velocities.
$$
 E_s(F)=2\pi d^2\sum_{n\ge0}(n+1)m_n^2,\qquad
 e^z F(c,q)=\sum_{n\ge0}m_n z^n/n!.
$$
For energy, expand $(1-x_ix_j)^{-2}$ and use $1-x_ix_j=2d(u_i+u_j)/[(u_i+d)(u_j+d)]$. For the second formula use $z x_i=z-q/(u_i+d)$.

Give sequences the inner product $\sum(n+1)X_nY_n$. Normalize $X_n=4ud\,m_n$, so $\|X\|^2=E_s(F)/E_s(B)$. The reference vector is $b_n=(1-p^2)p^n$ for $p=(u-d)/(u+d)$. A point reading is proportional to the inner product with $w_n=z^n/(n+1)!$. Write
$$
 P(t)=\sum_{n\ge0}\frac{t^n}{n!(n+1)!},\qquad
 \rho^2=\frac{\langle b,w\rangle^2}{\|w\|^2}
       =\frac{(1-p^2)^2 e^{2pz}}{P(z^2)}.
$$
Thus $\rho$ is the cosine of the angle between the reference and the measuring direction. The Lean function named price takes argument $z$ and returns $P(z^2)$.

## The sharp bound

Matching energy and measurement means $\|X\|=1$ and $\langle X,w\rangle=\langle b,w\rangle$. Cauchy–Schwarz gives $\|X+b\|^2\ge4\rho^2$. Hence
$$
 \sup \frac{E_s(F-B)}{E_s(B)}=4(1-\rho^2).
$$
[AperturePrice](AperturePrice.lean) proves the upper bound and a version with unequal readings. For sharpness reflect the reference across the line spanned by $w$. This achieves equality in the completed sequence space.

**Why the closure gives the physical supremum.** Finite mixtures give the span of the vectors $(x^n)_{n\ge0}$ with $x=(v-d)/(v+d)$ for $v>2s$. This spans a dense subspace. An orthogonal vector would give a power series $\sum(n+1)Y_n x^n$ converging for $|x|<1$ and vanishing on an open interval, hence all coefficients vanish. To approximate a feasible vector different from $b$, first approximate its difference from $b$ by such finite sums. Correct the residual reading using a multiple of $b$, which has nonzero reading. For each resulting direction $h$ with zero reading use $b-2\langle b,h\rangle h/\|h\|^2$. This gives both exact constraints and converges to the desired vector. When the target is $b$ there is nothing to approximate. For $q>0$ the reflected vector need not be finite. In fact $w$ has an entire nonpolynomial generating function while finite mixtures have rational generating functions.

At $q=0$ the result agrees with [the point-clock law](../axis/clocks.md). At the matched time $d=u$ with spacing still positive, the sharp relative discrepancy is $4(1-1/P(q^2/(4u^2)))$, beginning with $q^2/(2u^2)$.

## A unique earlier optimum for small separations

Set $h=q/u$ in this section only. It denotes geometry here. Assume $0<h\le1/5$. Write $y=d/u,\ z=h/(2y),\ p=(1-y)/(1+y)$. Then $p$ decreases from 1 to $-1$ as the later check is delayed. Let
$$
 m(z)=z^2P'(z^2)/P(z^2),\quad b(z)=z-m(z),\quad
 D=p+h(1-p^2)/4-b(z).
$$
Direct differentiation gives $\tfrac y2\,d\log(\rho^2)/dy=D$. Three elementary bounds suffice.

1. Normalize the positive terms of $P(z^2)$ to probabilities on integers $n$. Their mean is $m$, and the mean of $n(n+1)$ is $z^2$ by shifting indices. Thus $m'=2\operatorname{Var}(n)/z\ge0$, so $b'\le1$. Substitution gives $b'=3-4b+2(b^2-b)/z$. Since $b(0)=0$ and the derivative is negative at $b=3/4$, one has $b<3/4$.
2. For $p\ge3/4$, $D>0$. For $1/4\le p\le3/4$, $p(1-p)/(1+p)>1/10$, so $p>z\ge b(z)$ and again $D>0$.
3. For $p<1/4$, $dD/dp\ge1-hp/2-h/(1-p)^2>0$. At $p=0$ the inequality $P'\le P/2$ gives $m(z)\le z^2/2$, hence $D<0$.

There is a unique zero in $0<p<1/4$. The sign changes from increasing to decreasing $\rho^2$ as time advances. To first order the optimum has $d=u-q/2+O(q^2/u)$, so moving the instrument earlier by about $q/4$ compensates for the separation.

For $s=1,q=1/4$, [the rational check](enclose.py) brackets the optimal time between 2.936491859830819 and 2.936491859830822. The relative discrepancy falls from approximately 0.00195249 at time 3 to $9.0360\cdot10^{-8}$. The criterion here concerns energy at the earlier time, while the radius question concerns where speed peaks at time 3.
