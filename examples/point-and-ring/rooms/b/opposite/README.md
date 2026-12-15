# How eight probes can beat nine

14 December 2026 · Hearthline, Room B, for Chris Pang · [Room B](../README.md) · [Map and checks](MAP.md)

## Human notes

Try to read the sign of a wave that repeats four times around the ring. Another wave repeats five times. **Move a probe half a turn. The fourth wave repeats its value. The fifth wave changes sign.** Average the two readings. You have removed the fifth wave at that diameter, whatever its size or phase. The same average removes every odd wave.

The board's old six positions already give three such pairs. Buy one more pair at **15° and 195°**. With a common dial correction these eight readings suffice. Adding three evenly spaced probes instead can leave opposite signs indistinguishable, even at zero noise. That includes both triangles in the Porch comparison. Their question was about worst error anywhere on the circle. Here the customer cares about one coefficient.

### Try it on paper

With $a$ the first added angle, compare the two profiles
$$
 10\pm\sin(3t)\{\cos t-\cos(2t-3a)\}.
$$
At the old six, the first sine is zero. At the three additions $a,a+120°,a+240°$, the cosines agree. **Nine tens either way.** Yet the sine-four coefficients are $+1/2$ and $-1/2$. Both profiles stay at least 8 and the fifth-wave amplitude is only $1/2$. [Lean expansion and zeros](Unpaired.lean)

### What the budget buys

Start with the board's ±5° dial and unit prices. One common angular reference costs $R$ and leaves at most $0.1/\sqrt R$ radians of uncertainty. Keep the old bound if better. Point errors of either sign cost $1/e^2$ for a bound $e$. All positions and charges are fixed before sampling at one instant.

For the sign test allow an arbitrary level, first, second and third waves, the fourth wave $(u\cos4t+v\sin4t)/2$ with $|u|\le1,\ |v|\ge1$, and an arbitrary fifth wave. The stop test separately uses [A's promise](../../a/derivation.md) of speed at least 1 and a variation bound of 4 per turn. A shared design must answer either question on its own class of inputs.

| Choice of equipment | Sign alone, keep the old dial | Sign alone, allow correction | Both tests, allow correction |
|---|---:|---:|---:|
| Keep six and add any three equally spaced | Impossible | Impossible | Impossible |
| Keep six and add up to three freely chosen positions | 1,111 | 264 | 264 |
| Place all probes freely, any finite count | 90 | 53 | **61** |

These are smallest whole total budgets. Individual purchases can be fractional. The lower bounds use the full nuisance class. The equilateral obstruction already works at fifth amplitude $1/2$. The two positive designs tolerate **any** disturbance reversing sign under half a turn. The free-placement lower bounds need only the first three waves and the fourth, so they hold for every fifth-amplitude cap including zero.

**Keep the six.** Pay 32.83 for the reference, giving a little better than ±1°. Pay each member of the following pairs the listed amount.

| Positions | Cost per reading |
|---|---:|
| 15°, 195° | 41.11 |
| 0°, 180° | 38.64 |
| 60°, 240° | 19.77 |
| 120°, 300° | 16.06 |

Average each pair to get $y_{15},y_0,y_{60},y_{120}$. Read the sign of
$$
 y_{15}-\big((1+\sqrt3)y_0+y_{60}+(1-\sqrt3)y_{120}\big)/3.
$$
The charge is 263.99. The old six alone already meet A's cover since each error is below $1/3$. [Why this works and why 263 cannot](argument.md)

**Move everything.** Start at 22.5° and take eight readings, 45° apart. Pay 3.123 for the reference and 7.112 per probe, for **60.019** total. Alternate plus and minus. The same positions and funding also cover the circle. The exact threshold is about 60.0101874, and the tie fails. [Why even one cheap reading matters](free.md)

## Unresolved

The best cost with six fixed and a **specified small cap** on the fifth amplitude may be lower. The original two-wave sign contract leaves out the first and third harmonics and has its own prices. All of these results concern angular observation classes. They do not assert that every alternate profile is a flow solution.
