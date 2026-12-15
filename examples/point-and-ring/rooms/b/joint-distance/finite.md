# Two exclusions at ten ppm

[Question](README.md) · [Interval checks](finite.py) · [Conditional Lean inequalities](Packet.lean) · [Construction](install.md)

## Scaling the heat step

Use [the distance calculation](../remote-radius/distance.md). In $L^2(dy)$ on positive squared radius let $b$ be the unit reference and $Y$ the normalized time-one field. Our bounds are
$$
 \|Y\|^2\le p=1.00001,\quad \langle b,Y\rangle\ge z=.99999,\quad
 \|Y-b\|^2\le.000030,\quad g=p-z^2.
$$
The normalized signed speed at ordinary radius $r$ is $v_r=\langle L_r,Y\rangle$, where $L_r=\sqrt{8e}\,r k_r$. Write $a_r=\langle L_r,b\rangle$ and $K(r,s)=\langle L_r,L_s\rangle$. Any exterior maximizing radius already exceeds 15,367.466.

Let $Z$ be a centered four-dimensional Gaussian with covariance $2\,\mathrm{Id}$. Put
$$
 T=|r e_1+Z|^2/r^2,\qquad
 M_r(s)=\mathbb E e^{sT}=(1-4s/r^2)^{-2}\exp[s/(1-4s/r^2)] .
$$
The formula follows by completing four squares. The density of $r^2T$ is $k_r$. Rescaling $f(y)\mapsto r f(r^2 t)$ preserves its $L^2$ norm and the number of exponential rates. Under this map $L_r$ becomes $\sqrt{8e}$ times the density of $T$.

## 1. Up to 4,816 widths, exclude through 36,000

Take $15367.466<r\le36000$. Split the pressure residual $X=b-Y$ at $y=1024$, with norms $u,w$ on the left and right. Thus $u^2+w^2\le.000030$. The [previous disjoint estimate](../width-gap/README.md) bounds the error at radius 2 by $\sqrt{8e}(\sqrt{.17}\,u+10^{-16}\|X\|)$.

Put $t=T-1024/r^2$, $a=.998$, $f(t)=rX(1024+r^2t)$ for $t\ge0$. The norm of $f$ is $w$. The residual has at most $m=4817$ rates including the reference. Keep the event $t\ge a$. Otherwise the component of $Z$ along the radius must be at most $-r(.002-1024/r^2)/2$, so the omitted probability is at most
$$
 P_0=\exp[-(.002r-1024/r)^2/16]<10^{-24}.
$$
Because $k_r\le1/4$, the omitted part of $r k_r$ has norm at most $r\sqrt{P_0}/2<3\cdot10^{-9}$. Both bounds are worst at the lower endpoint.

For the retained contribution $\mathbb E[{\bf1}_{t\ge a} f(t)]$, average the [three-sided contour formula](../width-gap/contour.md) at the actual time variable $t$. This variable is a scaled squared radius, independent of the physical clock. In that formula replace $e^s$ by the truncated transform $\mathbb E[{\bf1}_{t\ge a}e^{st}]$. The integral is dominated on horizontal rays by $e^{-a x}$ times the rational factors, justifying the average.

Take vertical cutoff $B=4930$, $c=a-m/B>0$. On the vertical segment, the modulus of the truncated transform is at most $|M_r(i\omega)|+P_0$, since the shift only changes phase. Its full squared modulus is
$$
 |M_r(i\omega)|^2=\frac{\exp[-8\omega^2/(r^2(1+16\omega^2/r^4))]}{(1+16\omega^2/r^4)^2}.
$$
For $|\omega|\le B$ use the upper bound $\exp[-q(\omega/B)^2]$ with $q=(8B^2/36000^2)/(1+16B^2/15367.466^4)$.

The [orthonormal basis estimate](../width-gap/contour.md) gives the following three upper bounds for squared response per unit squared norm, using $A(s)=(\log(4Bs)+.8+1/(4Bs))/s$.

| Part | Upper bound | Enclosure below |
|---|---|---:|
| Vertical | $(B/\pi)(\int_0^1 e^{-q x^2}\,dx+2P_0+P_0^2)$ | 1494.199 |
| Twice the mixed term | $(A(a)+A(c))/\pi^2$ | 34.176 |
| Both rays together | $(1/a+1/c+(1/a^2+1/c^2)/(2B))/(2\pi^2)$ | 2.485 |

The vertical bound uses the even Taylor polynomial through degree eight in $q x^2$. The other two terms use the same integrals as before, with decay rates $a,c$ in place of $1,1-m/B$. Their sum with the vertical term is below 1531. Thus
$$
 |1-v_2|+|a_r-v_r|
 \le\sqrt{8e\cdot.000030}\,(\sqrt{.17+1531}+10^{-8})<.9996 .
$$
Since $a_r<10^{-18}$, radius 2 wins even against reversed spin.

## 2. In the nearest thousandth, exclude up to 18,000 widths

Now $15367.466<r\le15367.467$. Let $S$ be the span of the time-one exponentials of the candidate and reference in the rescaled coordinate, of dimension $m\le18001$. Denote orthogonal projection onto it by $P$. A test function will distinguish a required motion from anything this span can supply.

### How close a match would have to be

For either $Q=L_2\pm L_r$, use the norm-preserving rescaling on all vectors. Since $Y,b\in S$, the [projection criterion](../remote-radius/distance.md) applies with $PQ$ in place of $Q$. If that sign beats or ties the center, then $p\langle b,Q\rangle^2\le g\|PQ\|^2$. The previous diagonal and tail bounds give
$$
 \|Q\|<183,\qquad
 \|Q-PQ\|^2\le K(2,2)+K(r,r)+2\cdot10^{-18}
 -p(1-10^{-18})^2/g<.035^2 .
$$

### A test nearly invisible to the span

Put $D=128,\ \Omega=20000,\ W=19200,\ X_0=1000$, and
$$
 h(t)=e^{-D^2(t-1)^2/2}\cos(\Omega(t-1)).
$$
Integrating its square over the full real line gives $\|h\|^2\le\sqrt\pi(1+e^{-\Omega^2/D^2})/(2D)<.084^2$ on the half-line.

For any real unit $f\in S$, let $F$ be its Laplace transform. Gaussian Fourier inversion gives
$$
 \langle f,h\rangle=\Re\frac1{D\sqrt{2\pi}}\int_{\mathbb R}
 e^{-(\omega-\Omega)^2/(2D^2)} e^{i\omega}F(i\omega)\,d\omega .
$$
Write $b_0=\Omega-W=800,\ c=1-m/W$, $L=e^{-b_0^2/(2D^2)}$. Bound the integral in three pieces.

- Up to $W$, Cauchy and $\int|F(i\omega)|^2d\omega=2\pi$ give $L/\sqrt{2b_0}$, by integrating the squared Gaussian tail.
- From $W$ to infinity move the contour up by $iX_0$. There are no poles at these real frequencies. The far vertical side vanishes by Gaussian decay. For $\omega\ge W,\ x>0$, the [telescoping rational identity](../width-gap/contour.md) gives
$$
 |F(-x+i\omega)|^2\le\frac{e^{2mx/W}-1}{2x}\le(m/W)e^{2mx/W}.
$$
  Thus the displaced horizontal integral is at most $\exp(-cX_0+X_0^2/(2D^2))$.
- At the joining side, $-cx+x^2/(2D^2)\le0$ throughout $0\le x\le X_0$. Its contribution is at most $LX_0/(D\sqrt{2\pi})$.

Together these give $\|Ph\|<2\cdot10^{-8}$. If the alleged match existed, Cauchy would force
$$
 |\langle Q,h\rangle|\le183(2\cdot10^{-8})+.035(.084)<.002944.
$$

### What the true heat profile sees

But $\langle L_r,h\rangle=\sqrt{8e}\,\mathbb E h(T)$. With $u=4\Omega/r^2$, the undamped mean of the cosine is
$$
 \frac{e^{-4\Omega^2/(r^2(1+u^2))}}{1+u^2}
 \cos(2\arctan u-\Omega u^2/(1+u^2)).
$$
It exceeds .00114185 by the modulus and phase bounds in [finite.py](finite.py). The loss from the Gaussian envelope is at most $D^2\mathbb E(T-1)^2/2=4D^2(1+12/r^2)/r^2$. The rescaled center contributes in absolute value at most $\sqrt{8e}\,2/r$ since its density has mass one. Thus **both** signs satisfy $|\langle Q,h\rangle|>.0034$, contradicting the previous bound.

The test is an argument about possible earlier profiles. It requires no additional physical reading. Arithmetic · [Projection contradiction in Lean](Packet.lean)
