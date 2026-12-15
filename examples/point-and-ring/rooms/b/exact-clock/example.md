# How to make the two marks match

[Overview](README.md) · [Proof for a finite list](finite.md) · [One-width control](single.md) · [Intervals](bounds.py) · [Independent calculation](flow.py)

## The same brake on both trials

Use the [coaxial model](../../../total/Coaxial.lean) with $q=r^2$, velocity $(-y,x)F(t,q)$ and viscosity $1/2$. As derived in [the two-load calculation](../charge-record/reach.md),
$$
 F_t=2qF_{qq}+4F_q-\gamma F,\qquad
 Y(t)=g\pi\int_0^t\int_0^\infty q\gamma(s,\sqrt q)F(s,q)^2\,dq\,ds .
$$
Here $g>0$ is the common gain. Put $g=1$ for calculations. The equation for the angular factor is linear. Its free heat evolution $S_t$ is convolution by a Gaussian of variance $t$ per coordinate in four auxiliary dimensions. Write $U_t$ for the loaded evolution from zero. For nonnegative starting data,
$$
 e^{-t/100}S_t f\le U_t f\le S_t f
$$
through time 2, and the lower factor $e^{-.02}$ remains valid thereafter, by positive heat comparison. In particular a positive component remains positive.

The fixed annulus is $a=1.95^2\le q\le b=2.05^2$. The brake there has rate
$$
 \beta(t)=\tfrac1{100}e^{-1/(32t)},\qquad 0<t\le2 .
$$
It is zero at time zero, outside the annulus and after time 2. Its start is flatter than every positive power of time. The spatial edges may be sharp. All recorded work is cumulative and calculated from the loaded field. This schedule uses only the local brake. The [previous two-stage experiment](../charge-record/README.md) began instead with a brake reaching across the plane.

## Three widths

Let $f_d(q)=e^{-q/d}/d^2$. Then $S_t f_d=f_{d+2t}$. Define
$$
 B=f_2,\qquad H=f_{1/2},\qquad G=2\cdot10^8 f_{10^6}=e^{-q/10^6}/5000.
$$
Compare the reference $B$ with $s(B+xH+G)$. The broad component $G$ is very small near the instrument. The coefficient $x$ tunes the **split** between early and late charge. The positive multiplier $s$ tunes the **total**.

For the first and second intervals $E=(0,1/8]$, $L=(1/8,2]$, let $J_I(f,h)$ integrate the product $U_t f\,U_t h$ with weight $\pi q\beta(t)$ over the annulus and interval $I$. Write $[fh]_I=J_I(f,h)/J_I(B,B)$. With the scale still set to one, the ratio to the corresponding reference increment is
$$
 R_I(x)=1+2[BG]_I+[GG]_I+2x([BH]_I+[HG]_I)+x^2[HH]_I .
$$

### Why there is an exact match

[The interval calculation](bounds.py) encloses the constant, linear and quadratic coefficients of $R_E-R_L$ in
$$
 [-.00574,-.00364],\qquad [-2.09,-1.81],\qquad [-1.46,-1.29].
$$
This polynomial is positive at $-.004$, negative at $-.001$ and strictly decreasing on that interval. A tighter calculation retains opposite signs at $-.0035,-.0017$. Take its unique root there. Since $R_E>1$, the scale $s=1/\sqrt{R_E(x)}$ exists and lies between .99430 and .99474. It matches both increments and hence both cumulative levels exactly. The argument uses an existence theorem, so rounding either coefficient is unnecessary. [Lean check](TwoMarks.lean)

At startup $H/B\le16$ and $|H'|/|B'|\le64$ in squared radius. Thus $B+xH$ stays positive and strictly decreasing, as does the challenger. At time 3 the loaded reference speed at radius 2 is at least $2 e^{-.02-.5}/64>.01857$. Outside the open band the free reference has its largest speeds at the two edges, both below .01522. Positive comparison proves the reference band.

For the challenger before the common rescaling, the loaded speed at radius 1,000 is at least the contribution from $G$ there,
$$
 e^{-.02}\,1000\,(2\cdot10^8)\, e^{-10^6/(10^6+6)}/(10^6+6)^2>.07211 .
$$
Here the remaining field $U_3(B+xH)$ is positive. Through radius 3 the upper bound is $3(1/64+1/5000)=.047475$ since $x<0$. The same strict comparison holds after rescaling. These continuous profiles decay at infinity by the Gaussian upper bound, so maxima exist.

### Where the histories separate

Put $M=(1/8,1/2]$. The relative shortfall at $1/2$ is exactly
$$
 \frac{J_M(B,B)}{J_E(B,B)+J_M(B,B)}
 \frac{R_E(x)-R_M(x)}{R_E(x)} .
$$
Throughout the tighter root bracket [the check](../../EVIDENCE.md) encloses the shortfall between 492 and 2,731 parts per million. That single extra mark distinguishes this pair in exact arithmetic. Its gap fits even a single 0.3% error relative to the reference, with an exact challenger report.

## How the bounds are checked

For positive basis terms of widths $u=d+2t$, $v=d'+2t$, the free spatial integral uses $p=1/u+1/v$ and
$$
 \int_a^b q e^{-pq}\,dq
 =\frac{(1+pa)e^{-pa}-(1+pb)e^{-pb}}{p^2}.
$$
It decreases with $p$, so endpoint bounds suffice. Multiply by the two angular prefactors and the switching rate. The checker integrates by bounding each entire closed time cell, using monotonicity of the switch and zero as its lower endpoint at the origin. For a cell group ending at time $T$, each free product integral times $e^{-T/50}$ is a lower bound on its loaded counterpart. The free integral itself is an upper bound. The divisions use independent numerator and denominator enclosures. There are 256 cells for E, 640 for L and 384 for M. The root uses the actual loaded coefficients inside those enclosures.

[The independent check](flow.py) instead evolves each component with a radial finite-volume discretization. In the four-dimensional heat coordinates, use cell volumes $(r_{i+1}^4-r_i^4)/4$, face flux $r^3(F_{i+1}-F_i)/(2\Delta r)$ and implicit midpoint time steps. The ring boundaries lie on cell edges. Doubling resolution gives the following results.

| Radial step | Correction $x$ | Scale $s$ | Shortfall at ½ in ppm |
|---:|---:|---:|---:|
| .05 | −.002394958 | .994477882 | 1396.55 |
| .025 | −.002398457 | .994480803 | 1399.37 |
| .0125 | −.002399329 | .994481529 | 1400.08 |

An initial trial omitted the division by grid spacing in the face gradient. It failed the mark comparison. The corrected runs above use the gradient and halve both steps together. The finite box ends at 16 and checks only the local readings. The full-plane estimates above establish the remote peak comparison.
