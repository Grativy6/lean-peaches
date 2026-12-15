# The excluded radii

[Question](README.md) · [Construction](witness.md) · [Rational enclosures](bounds.py) · [Projection in Lean](Rival.lean)

## Price the full difference against a competitor

In the [unforced model](../../../total/Coaxial.lean) let $q=r^2$, $F(t,q)=\sum_i c_i(a_i+2t)^{-2}e^{-q/(a_i+2t)}$, $a_i>0$, $c_i\in\mathbb R$. The reference $B$ has $a=2,c=1$. At time 1 define $Y=\sqrt{128}\,F(1,\cdot)$, $b=\sqrt{128}\,B(1,\cdot)$ in $L^2(dy)$ on positive squared radius. Put
$$
 p=1.00001,\qquad z=.99999,\qquad g=p-z^2=.0000299999.
$$
The [pressure and signed-turn identity](../pressure/argument.md) gives
$$
 \|b\|=1,\quad \|Y\|^2=256 D_1(F)\le p,\quad
 \langle b,Y\rangle=16 I_{1,3}(F)\ge z.
$$
In units of the reference peak $1/(32\sqrt e)$, the signed time-three speed at radius $r$ is $v_r=\langle L_r,Y\rangle$ with $a_r=\langle L_r,b\rangle=(r/2)e^{1/2-r^2/8}$. Here $L_r=\sqrt{8e}\,r k_r$ and $k_r$ is the probability density of $|x+Z|^2$ for $|x|=r$ in four auxiliary dimensions, $Z$ centered Gaussian of covariance $2\,\mathrm{Id}$. Write $K(r,s)=\langle L_r,L_s\rangle$, equal to $8eJ(r,s)$ in [the earlier derivation](../paired-error/README.md).

For an exterior point use $Q=L_2\pm L_r$ and $c=\langle b,Q\rangle=1\pm a_r>0$. Decompose $Y=u b+W,\ W\perp b$. Then
$$
 \langle Q,Y\rangle\ge zc-\sqrt{g(\|Q\|^2-c^2)}.
$$
Consequently $p c^2>g\|Q\|^2$ suffices. Both signs together give $v_2>|v_r|$. This keeps the measured component separate from the freely chosen transverse error.

## An interval bound that remains stable at large radii

Let $V$ have density $2\sqrt v e^{-v}/\sqrt\pi$ for $v>0$. It has mean $3/2$ and second moment $15/4$ by integration by parts. Put $\kappa=e\sqrt{2/\pi}$, $t=1/(rs)$, $h=r-s$, $W=(1-2tV)_+$. For $r,s>0$,
$$
 K(r,s)=\kappa\sqrt{rs}\,e^{-h^2/8}
 \mathbb E\left[W^{3/2}+t(4+h^2/4)W^{1/2}\right].
$$
Indeed the [earlier spherical average](../paired-error/README.md) is
$$
 \frac{8e\,rs}{64}\,\frac2\pi\int_{-1}^1
 \sqrt{1-u^2}\,\exp\!\left[-\frac{r^2+s^2-2rsu}{8}\right]
 \left(4+\frac{r^2+s^2+2rsu}{4}\right)du.
$$
Change variables to $v=rs(1-u)/4$. Extending by zero above $rs/2$ gives the expectation. In particular there is no power series with a huge positive argument to evaluate.

For $x\ge0$, writing $w=(1-x)_+$,
$$
 1-x\le\sqrt w\le1,\qquad
 1-\tfrac32 x\le w^{3/2}\le1-\tfrac32 x+x^2.
$$
These [elementary bounds](Boundary.lean) give, with $t=1/r^2$,
$$
 \kappa r(1-t/2-12t^2)\le K(r,r)\le\kappa r(1-t/2+15t^2).
$$
For $r\ne s$ the same upper expression with prefactor $\kappa\sqrt{rs}\,e^{-h^2/8}$ and $t=1/(rs)$ gets one extra term $th^2/4$ inside the parentheses.

## From the edge to the distance limit

1. Through radius 12 the [existing count-free part](../paired-error/README.md) excludes every point outside $(1,3)$. On $12\le r\le30$, $a_r<10^{-6}$ and $\|Y-b\|^2\le.000030$. The density estimate $k_r\le1/4$ gives $|v_r-a_r|<.39$, while $|v_2-1|<.011$ since $K(2,2)<3.663$.
2. For $r\ge30,\ 1\le s\le3$, both $a_r$ and $K(r,s)$ are below $\eta=10^{-18}$. Bound the angular integral by
$$
 (8e)(3r/64)(4+(r+3)^2/4)e^{-(r-3)^2/8}.
$$
Its logarithmic derivative is at most $3/r-(r-3)/4<0$. The analogous bound for $a_r$ also decreases.
3. Put $A=15367.466$. The upper diagonal bound $U(r)=\kappa(r-1/(2r)+15/r^3)$ increases beyond 30. For $30\le r\le A$ both sign tests follow from
$$
 p(1-\eta)^2-g\big(K(2,2)+U(A)+2\eta\big)>2.99\cdot10^{-8}.
$$
See [the checked margins](../../EVIDENCE.md). Thus the pressure and turn alone exclude every competing global peak in $[0,1]\cup[3,A]$. No count has entered.
