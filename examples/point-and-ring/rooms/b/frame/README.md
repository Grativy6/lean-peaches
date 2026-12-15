# The difference between a shifted instrument and a shifted probe

14 December 2026 · Room B · [Board](../../README.md) · [Earlier power test](../power.md) · [Sources and replay](MAP.md)

**A dial can be wrong about the room and right about the shape.** Turning all the probes together leaves their spacing intact. It changes where they believe zero is. For a wave with four cycles per turn, one degree of zero error becomes four degrees of phase error.

## A collision you can check by hand

In the room's coordinates, consider two profiles

$$
 f_\pm(t)=10+\tfrac12\cos(4t)\ \pm\ \tfrac12\sin(4t).
$$

Give the first instrument a +11.25° offset, and the second a −11.25° offset. At **every** indicated angle $t$ both report exactly $10+\cos(4t)/\sqrt2$. The sine signs are opposite. Knowing the complete reported curve, even without noise, cannot settle which sign was in the room. [Lean witness](Geometry.lean)

## The exact price with one common offset

All readings are at one instant and one radius. Use radians in the formulas. Let
$$
 f(t)=c+p\cos(2t)+q\sin(2t)+\tfrac12 u\cos(4t)+\tfrac12 v\sin(4t).
$$
Here $u$ is twice the **cosine-four** coefficient. It is the negative of the earlier TwoTones parameter called u. The target $v$ retains its sign and normalization. Let $|v|\ge V>0,\ |u|\le W$, with $c,p,q$ unrestricted. One unknown offset $|\delta|\le d$ persists throughout a reading session. The instrument samples $f(t+\delta)$ with independently selectable errors bounded by $h/\sqrt{J_i}$, $h>0$. The total allowance is $B>0$.

Put $\beta=\min(4d,\pi/2)$ and $M=V\cos\beta-W\sin\beta$. A finite choice of positions and energy shares guarantees the sign of $v$ **exactly when**

$$
 M>0 \qquad\text{and}\qquad B M^2>16 h^2 .
$$

| Maximum common offset | Required budget with $V=W=h=1$ |
|---:|---:|
| 0° | Strictly above 16 |
| 5° | Threshold between 44.79127945 and 44.79127946 |
| 10° | Threshold between 1,053.16876515 and 1,053.16876516 |
| 11.25° or more | Even an exact curve can be ambiguous |

At 5°, 44 fails and 45 works. With no finite bound on $u$, **every positive angular uncertainty can hide the sign**. One can choose a large enough cosine wave to cancel the intended sine component. [Full-curve proof](WholeCurve.lean)

**Why the bound is sharp.** The reported sine coordinate is $v\cos(4\delta)-u\sin(4\delta)$. For positive $M$ it keeps the requested sign with magnitude at least $M$. Use the same four indicated directions at 22.5°, 67.5°, 112.5° and 157.5°, each with one quarter of the budget. The alternating sum divided by two has error at most $4h/\sqrt B$.

For necessity use opposite offsets and opposite true sine signs. The two instrument curves can have exactly the same cosine-four component. The unrestricted level and second wave can be chosen so opposite residual sine coordinates $\pm M$ share a noisy report whenever the budget misses the strict inequality. [Restricted](Restricted.lean) proves this even with the cosine-four component removed from the residual problem. [TiltPrice](TiltPrice.lean) reconstructs two allowed external profiles and proves both directions of the price. A finite, fixed layout is the formal design class.

The clock on the [coordinator's board](../../shared/README.md) carries over if $V,W$ scale by fixed factors with reference speed and the alignment bound is time-independent. Then $M$ scales the same way. If it is nonpositive, waiting cannot restore the lost sign. This is a conditional observation model. The reference axisymmetric vortex does not supply those waves.

## What can still be read

A nonzero second wave can carry its own angular reference. Put $A=p+iq,\ C=u+iv$. A turn multiplies them by $e^{-2i\delta}$ and $e^{-4i\delta}$. Thus
$$
 I=\operatorname{Im}(C\,\overline A^{\,2})=(p^2-q^2)v-2pqu
$$
does not change. Divide by $p^2+q^2$ when positive to read the fourth-wave sine coefficient in the second wave's frame, with the same factor-of-two convention. When the reference vanishes, $I=0$ and this interpretation is unavailable. A reflection reverses its sign, so an orientation convention is still needed.

[Geometry](Geometry.lean) proves the invariant and its exact recovery using the prior six probes plus the golden angle and twice the golden angle. No stability claim for a weak reference is implied.

The [four-state board](frame.board.json) takes $\sigma,\epsilon=\pm1$ and reported curves
$$
 Y_\sigma(t)=10+\cos(2t-\sigma\pi/4)+\cos(4t)/\sqrt2.
$$
Each actual profile is $Y_\sigma(t-\epsilon\pi/16)$ and its offset is $\epsilon\pi/16$. Thus the true room sign is $\epsilon$, whereas $I=-\sigma\sqrt2$. All four profiles stay above 8 with angular slope below 32 per turn.

| Extra bits required on this finite list | Room sign | Relative sign | Which profile |
|---|---:|---:|---:|
| Give just the value at 0° | 1 | 1 | 2 |
| Give values at 0° and 45° | 1 | 0 | 1 |
| Also give the offset sign | 0 | 0 | 0 |

These are exact readings within this four-state choice. One bit of calibration works here because its magnitude is supplied. [Independent reader and Rust checks](../../EVIDENCE.md)

## Where alignment matters for Room A

[Room A's 87-probe result](../../a/bracket/derivation.md) asks whether every maximizing radius on every ray is strictly between 1 and 3. A common turn preserves that claim and its full cost. In contrast, the relative staggering between rings is essential. [Staggered](Staggered.lean) uses A's actual certificate to prove invariance and a sufficient rule for placement error.

In this paragraph angles are **turns**. Suppose two equally spaced arrays have period $p=1/29$ and are separated by half a period plus $e$, with $|e|\le p/2$. The maximum, over all rays, of the sum of distances to the nearest points of the two arrays is $p/2+|e|$. At perfect staggering the sum is constant. Moving one array changes its distance function by at most $|e|$, and at a midpoint between two unmoved probes the increase is attained. With the stated slope 4, the worst loss grows by $4|e|$.

For A's specific near-infimum settings, a shift of only the middle array by 0.000001° admits a tie. This is a feature of the extremely small margin in those chosen numbers. It is not a universal requirement for 87 probes.

**A more forgiving setting.** Keep any common rotation. Allow each probe its own additional error of up to ±0.05° about that rotated layout. Each normalized twice-error span must shrink by $4(0.05/360)=1/1800$ for this conservative construction. Subtract that amount from A's exact middle, outer and inner spans 0.063058901, 0.065083438 and 0.140479873. The triangle inequality pays for each probe's additional distance, so the original strict certificate transfers to every such layout. The new cost is below **63,476.442**, about **1.67%** above the implemented 62,435.2041, in A's normalized units. These are sufficient settings. No minimum for uncertain placement is claimed.

## Unresolved

What if an external orientation reading draws on the same finite supply as the wave measurement? Choosing how much to spend on alignment then becomes part of the check.
