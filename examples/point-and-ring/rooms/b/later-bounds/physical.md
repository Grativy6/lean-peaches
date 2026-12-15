# Which distinctions survive a better proof?

[Human version](README.md) · [Direct proof through 321](Tighter.lean) · [Exact cost of future answers](labels.md)

Use the [original unforced flow](../../../total/Coaxial.lean) with density one and viscosity $1/2$. Write $q=r^2$. Every angular profile is a finite real linear combination of $e^{-q/(a+2t)}/(a+2t)^2$ with $a>0$. Tangential speed with sign is radius times that profile. Let $B$ be the unit term at $a=2$, with peak radius 2 at time 3. The inputs are
$$
 D_1(F)\le (1+p/10^6)/256,\qquad I_{1,3}(F)\ge (1-d/10^6)/16 .
$$
Pressure is measured relative to infinity. The turn is signed and unwrapped. If the same flow additionally satisfies these inequalities with $u,v$, it also satisfies them with $\min(p,u),\min(d,v)$. [Later.update_sound](Later.lean) applies the exact rule with these actual bounds.

## A finite cap where a shorter answer suffices

At $b=p+2d\le137$, alter one inequality in [the earlier moment proof](../one-total/README.md). For the five coefficients $r$ and corresponding moments $x$ use
$$
 r x\le70x^2+r^2/280
$$
from $(140x-r)^2\ge0$. Relative to the reference peak, the loss at radius 2 is strictly below
$$
 \frac{(70+.5)137}{10^6}
 +\frac{196297}{73728\cdot280}
 +.04(1.649-1.6484375)
 <.0193.
$$
The half unit accounts for $d\le b/2$. Thus more than .9807 of the peak remains. Through radius 12, the [coordinator's comparison](../../../total/AllowanceBand.lean) already bounds exterior speeds by .935. Beyond 12 use the older count estimate and the reference tail of at most .000001. At a cap of 321,
$$
 21747000\cdot322\cdot137=959347158000 < 980699^2=961770528601 .
$$
This makes every exterior speed smaller than the one at radius 2. The comparison requires no subsequent measurement. It holds for all original splits, so a receiver knowing the total and this cap can certify the band with zero additional bits. The Lean proof `RingLab.Later.through321` starts with the mixture assumptions. At 322 this last inequality stops working. The actual optimum is a separate question.

## With the cap missing, a counterexample is possible at every positive allowance

With no common count, coefficient or energy limit, the physical guarantee is equivalent to both effective allowances being zero. The zero case follows from the [pressure identity](../pressure/argument.md), or directly from [OneTotal.sound_total](../../../total/OneTotal.lean) with no cap.

For the converse write $P,D$ for the effective pressure and turn allowances in fractional units after all updates. Use the normalized time-one profile $Y=\sqrt{128}F(1,\cdot)$, $b_0=\sqrt{128}B(1,\cdot)$ in $L^2$ of squared radius. Then
$$
 \|b_0\|=1,\quad\|Y\|^2\le1+P,\quad\langle b_0,Y\rangle\ge1-D .
$$
If $P+2D>0$, choose $\max(0,1-D)<z<\sqrt{1+P}$ and $\lambda>0$ with $z^2+\lambda^2<1+P$.

A unit real exponential sum $h$ can have arbitrarily high $h(1)>0$. For example normalize $[4x(1-x)]^m$, $x=2^{-y}$, by its $L^2(dy)$ norm. Its value at 1 before normalization is one. Its squared integral tends to zero by domination by $16\cdot2^{-2y}$ and pointwise decay away from 1. Its binomial expansion uses $m+1$ terms. Fix $m$ so $\sqrt{8e}\lambda h(1)>z$.

The [realizable dilation](../width-gap/witness.md) now takes $Y_T(y)=z b_0(y)+(\lambda/T)h(y/T^2)$. For each term $c e^{-\mu y}$ of $h$ the needed physical starting width is $T^2/\mu-2>0$ for large $T$. The inner product with the reference tends to $z$, and squared norm tends to $z^2+\lambda^2$. At time 3 the maximum speed through radius 3 in reference units tends to $z$ while the speed at radius $T$ tends to $\sqrt{8e}\lambda h(1)>z$. The inequalities are strict, hence some finite mixture satisfies all bounds and fails the band. This last construction is a hand proof.

## The missing-cap bit at 137

The old pressure allowance is always positive on this odd total. Consider a subsequent pressure excess allowance of zero and no new turn information. A split with $d=0$ now forces the reference. Each split with positive $d$ still allows a distant faster ring by the construction above. The distinction survives **every** sound proof that answers whether the evidence forces the band.

More generally with no cap, an odd total of at least 3 has two continuation classes. An even positive total has separate endpoints for $p=0$ and $d=0$ plus a middle when it exists. For total 2 there are only the two endpoints. Totals 0 and 1 each have a single class. This is exactly the zero-cutoff instance of [the label formula](labels.md).
