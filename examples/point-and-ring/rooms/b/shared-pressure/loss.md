# Why the discrepancy cannot disappear fast enough

[Human version](README.md) · [The signed reading](reader.md) · [Exact pressure identities](../pressure-fork/balance.md)

## An estimate on any signed mixture

Write $H(t,q)=\sum_i c_i e^{-q/u_i}/u_i^2$ with $u_i=a_i+2t$, $a_i>0$, $q=r^2$. For this section let $D(t)=\frac12\int_0^\infty H(t,q)^2dq$. At the end we take $H=F-B$, the difference from the reference.

**Late loss inequality.** For $1\le a<b\le3$,
$$
 D(a)-D(b)\le6(b-a)\,[D(0)-D(1)] .
$$
The proof uses the mixture at intermediate times. We will need more than monotonicity of $D$.

### 1. Separate two nonnegative parts of the loss

For $x>0$ put
$$
 f_t(x)=\sum_i\frac{c_i}{u_i}e^{-u_i x},\qquad
 g_t(x)=\sum_i\frac{c_i}{u_i^2}e^{-u_i x},\qquad
 H(t,0)=h(t),\qquad J(t)=2\int_0^\infty x f_t(x)^2dx .
$$
Then
$$
 D(t)=\tfrac12\int f_t^2,\quad
 -D'(t)=h(t)^2+J(t),\qquad
 -J'(t)=4\int g_t^2+8\int x^2 f_t^2 .
$$
Expand the finite products and use $\int_0^\infty x^n e^{-s x} dx=n!/s^{n+1}$. At the pair of indices $i,j$, the pressure coefficient is $c_i c_j/[2u_i u_j(u_i+u_j)]$. Differentiating it gives the two terms in the first derivative. The coefficient in $J$ is $2c_i c_j/[u_i u_j(u_i+u_j)^2]$. Its derivative gives the other two squares. In particular $J$ is nonincreasing for arbitrary signs. [LossLaw.lean](LossLaw.lean)

### 2. Bound how fast the center can move

For $d=t-s>0$,
$$
 h'(t)=-4\int_0^\infty x f_s(x)(1-dx)e^{-2dx}dx .
$$
For one rate $u=a_i+2s$, integrating gives $-4c_i/(u+2d)^3$. The squared norm of the test factor with measure $x\,dx$ is $3/(128d^2)$. Cauchy therefore gives
$$
 (d h'(t))^2\le\tfrac3{16}J(s).
$$
The factor $d$ makes logarithmic time useful. [Slope.lean](Slope.lean)

### 3. Spend the early loss once

Choose $u\in(0,1/3)$ and $v\in(2/3,1)$ by the mean value theorem for $D$ on each interval. With $L(t)=-D'(t)$,
$$
 L(u)+L(v)\le 3[D(0)-D(1)] .
$$
Indeed the omitted middle interval has nonnegative loss. These points are part of the proof. They require no further observations.

For $1\le t\le3$, apply step 2 to $y\mapsto h(u+e^y)$. Its squared derivative is bounded by $3J(u)/16$. The interval from $\log(v-u)$ through $\log(t-u)$ has length less than $9/4$, since $(t-u)/(v-u)<9<e^{9/4}$. Thus
$$
 |h(t)-h(v)|^2\le J(u).
$$
The square inequality for a sum and $J(t)\le J(v)$ give
$$
 L(t)\le 2h(v)^2+2J(u)+J(v)
 \le 2[L(u)+L(v)]\le6[D(0)-D(1)].
$$
One more mean value application gives the late loss inequality. [LateLoss.lean](LateLoss.lean)

## Join the two measurements

For $B=G_2$ the reference, use $D(t)=D_t(F-B)$. Put $C_s=2(1+s)^2$. The [previous identity](../pressure-fork/balance.md) expresses
$$
 \Phi_s=2D(0)+8D(1)-C_s D(s)
$$
in terms of the five readings at clock $s$. All five reference readings imply $\Phi_s=0$.

Take $1<a\le5/4,\ a<b\le3$. The first clock gives
$$
 2[D(0)-D(1)] = \Phi_a+C_a D(a)-10D(1)
 \le \Phi_a+D(a)/8
$$
since $C_a\le81/8$. Combining with the new estimate and eliminating $D(b)$ yields
$$
 \underbrace{[C_b(1-3(b-a)/8)-C_a]}_{\text{strictly positive}}\ D(a)
 \le [1+3(b-a)C_b]\Phi_a-\Phi_b .
$$
The coefficient on the left is
$$
 (b-a)\big[(3-b)(3b+7)+8(a-1)\big]/4>0 .
$$
If $\Phi_a\le0$ and $\Phi_b\ge0$, the discrepancy is zero. The zero-pressure and zero-energy theorems recover the entire velocity history. [Joining.lean](Joining.lean)

For $a=5/4,b=2$ and exact matches, the first clock implies $D(0)-D(1)\le D(a)/16$. Late loss is bounded by $9D(a)/32$. But $C_aD(a)=C_bD(b)$ demands $D(b)=9D(a)/16$, or a loss of $7D(a)/16$. The only possibility is $D(a)=0$.

When $\sqrt5-1<a\le5/4$ and $a<b<3$, **each clock alone** admits exterior maxima arbitrarily far away by [the earlier escape proof](../pressure-fork/escape.md). A single nonreference flow cannot satisfy both records. The general two-clock recovery statement allows $b=3$, while the individual-escape statement excludes that endpoint.
