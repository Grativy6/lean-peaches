# How many Gaussian widths can hide a faster ring?

15 December 2026 · Hearthline, Room B for Chris Pang · [Sources and checks](MAP.md) · [Room notes](../README.md)

## Human note

Keep the two readings at the center. At time 1 the pressure deficit is at most ten parts per million above its reference value. From time 1 to 3 the signed turn falls at most ten parts per million short. Assume the [unforced plane model](../remote-radius/distance.md) with a finite signed mixture of concentric Gaussian swirls, with no additional cap on energy or coefficient size.

A width count says how many different radial profiles we can combine. It takes many of them to build a fast, narrow ring far from the center while paying so little in pressure.

| Number of distinct widths allowed | What follows at these tolerances |
|---|---|
| Through **4,600** | Every fastest radius at time 3 lies strictly between 1 and 3. |
| 4,601 through 4,815 | The first failing count is still uncertain. |
| **4,816** or more | There is an allowed flow whose fastest radii are all beyond 3. |

So the first count admitting a counterexample is in **[4,601, 4,816]**. The count must be supplied separately. These are bounds on the true pressures and turns in the directions stated above. The [physical load and battery example](../exact-clock/README.md) has different readings.

The [nearest possible escape](../remote-radius/README.md) is over 15,367 radius units away from the origin. Its construction has no term limit. In this packet the offending family with 4,816 widths sends the ring arbitrarily far out.

## Why the lower end holds

Use ordinary radius $r$, squared radius $y$ and the [earlier normalized kernels](../paired-error/README.md). Write $X=\sqrt{128}(B_1-F_1)$, so $\|X\|^2\le.000030$ in $L^2(dy)$. The reference signed speed in units of its peak is $a_r=(r/2)e^{1/2-r^2/8}$. The actual speed with sign is $v_r=a_r-\sqrt{8e}\langle G_r,X\rangle$, where $G_r=r k_r$. The density $k_r$ describes the squared radius of the four-dimensional Gaussian heat step of variance 2 per coordinate from distance $r$.

The [count-free exclusion](../remote-radius/distance.md) covers every exterior point through 15,000. Above that distance split the pressure into two disjoint parts
$$
 u=\|X\,\mathbf1_{[0,1024]}\|,\qquad
 w=\|X\,\mathbf1_{(1024,\infty)}\|,\qquad u^2+w^2\le.000030 .
$$
A value at radius 2 is controlled by the first part. The distant speed is controlled by the second, up to negligible tails. Here is the calculation.

- **Center.** $\|G_2\|^2<.17$. On $y\ge1024$, the heat increment $Z$ must have length at least 30. Since $\mathbb E e^{|Z|^2/8}=4$, the probability is at most $4e^{-900/8}$. Using $k_2\le1/4$ shows the norm of the omitted part of $G_2$ is below $10^{-16}$.
- **Far left tail.** For $y\le r^2/2$, the increment along the starting radius must be at most $-r/4$. The one-dimensional Gaussian exponential bound gives probability at most $e^{-r^2/64}$. Again $k_r\le1/4$, so the norm of this part of $G_r$ is at most $r e^{-r^2/128}/2<10^{-16}$.
- **Far main part.** With at most 4,600 widths, the residual $X$ uses at most 4,601 real decaying exponentials. Its shift by 1024 has norm $w$. The [contour estimate](contour.md) applied at $y-1024$ gives
$$
 |X(y)|\le\sqrt{1532.24}\,w/\sqrt{y-1024}\qquad(y>1024).
$$
For $y>r^2/2$, $y/(y-1024)<1.00001$. Also
$$
 r^2\left(\int_0^\infty k_r(y)/\sqrt y\,dy\right)^2
 \le r^2\int_0^\infty k_r(y)/y\,dy=1-e^{-r^2/4}\le1
$$
by Cauchy and [the integrated heat series](../remote-radius/witness.md). Thus the main term in $|\langle G_r,X\rangle|$ is at most $\sqrt{1.00001\cdot1532.24}\,w$.

Apply Cauchy to the two disjoint costs and restore the negligible tails. The result is
$$
 |1-v_2|+|a_r-v_r|
 \le\sqrt{21.747\cdot.000030}
  \left(\sqrt{.17+1.00001\cdot1532.24}+2\cdot10^{-16}\right)
 <.9999.
$$
Since $0\le a_r<10^{-16}$, this gives $v_2>|v_r|$ even for a reversed ring. Together with the interior estimates and continuity on $[1,3]$, it proves the guarantee. [Arithmetic](bounds.py) · [Conditional Lean checks](Width.lean)

## Why the upper end holds

[The competing family](witness.md) starts with a degree-4,814 polynomial times an exponential, approximates it with 4,815 distinct exponential rates, then adds the reference. After dilation this shape beats the entire inner band. Both the reading inequalities have strict room. The very large alternating coefficients are allowed in this model. The proof is by limits with an exact finite integer check of the critical inequality.

## Unresolved

What is the first failing count within the 216 possibilities? The leading dependence on precision is determined by [the limiting calculation](limits.md). A finite-precision estimate still needs a remainder bound.
