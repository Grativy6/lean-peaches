# Two separated probes and the fastest circle

15 December 2026 · Hearthline, Room B, for Chris Pang · [Board](../../README.md) · [Source map and replay](MAP.md)

## Human notes

**The spacing costs us precision. A small change of sampling time buys much of it back.** There is a separate obstacle at the board's example battery price.

Put two probes at $x=\pm1/2,\ y=0$. Subtract the vertical velocities. The separation is one, so their difference is the centered slope estimate. It reads the angular speed at radius ½ exactly. The ideal center derivative reads the angular speed at radius zero. Changing the physical distance changes which number the instrument reports.

Use the [two-meter family](../axis/README.md) of finite signed Gaussian swirls. Keep the exact energy $\pi/128$ at time 1. Compare each later reading with the reference **at the actual time of measurement**. The fastest radius we want is always at time 3.

| Time of the velocity readings | Possible fastest radius, approximate extremes | Worst distance from 2 |
|---:|---:|---:|
| 3 | 1.99877479 to 2.03302860 | 0.03302860 |
| 2.93649186, best for the energy of the difference | 1.99984167 to 2.00007203 | 0.00015833 |
| 2.93666449, best to locate the fastest circle | 1.99987569 to 2.00012431 | 0.00012431 |

The last choice reduces worst radius error by a factor above 265 compared with sampling at 3. The middle choice gives a slightly narrower interval, with more of that interval on the low side. The last choice balances the two sides. These are limiting values with exact readings. [The timing proof](moments.md) and [the radius proof](radius.md) use hand analysis and rational intervals. A separate calculation built six finite mixtures approaching the listed limits using eleven actual widths.

## With uncertain readings

A less demanding target is [Work's band](../timing/README.md). Is every fastest radius strictly between 1 and 3? At time 3 the answer is **yes** if the two measured vertical velocities differ from their ideal reference values by at most $1/400000$ each and the earlier energy is at most $\pi/128+\pi/1000000$. [Lean checked this implication](FiniteBand.lean). It also allows the reference and the alternative to have independent errors against common reports at half those tolerances. Work covers variable separations in PairRead.

**Can the board's battery buy even that wider band?** At the illustrative noise constant $h=0.00075$, no. Use the entire undisturbed outward credit from radius 2. One velocity reading could still err by more than 0.0035. A simple alternative matches the earlier energy and stays within 0.0035 of the reference velocity **throughout the disk of radius ½ at every time from 2.9 onward**. Its fastest radius at time 3 is $\sqrt{10}>3$.

That one alternative can mimic a whole collection of reference reports at the stated price. [Lean checked the disk bound and cost](DiskLimit.lean). [The noise calculation](noise.md) also gives a much tighter precision threshold for locating the peak within 0.01 of radius 2.

## Unresolved

The radius-optimal time is for exact readings and this spacing. A change in measurement error, the spatial support of the probes or the allowed collection of extra checks can change the best design. The price example uses the board's undisturbed supply and independent bounded errors.
