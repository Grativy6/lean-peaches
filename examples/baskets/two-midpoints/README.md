# Two midpoints

[Play](index.html) · [One page](example.pdf) · [Read the proof](ARGUMENT.md) · [Replay](MAP.md)

**The same seven gaps win at every margin. No other seven tie.**

On this 62-gap sunflower, let c be the minimum distance from a contact to the edge of its original unit square. For 0 ≤ c ≤ 497/2792, the gentlest possible change in heading is

~~~text
180° − arctan((339815 − 894c − 8c²) / (187389 + 3246c)).
~~~

Use degrees for the arctangent. At any greater clearance seven hits are impossible. The two finite arms share a freely placed endpoint. It lies outside the shared lens at the optimum.

| Clearance | Least turn | Corner contacts on the winning path |
| --- | ---: | --- |
| Zero | 118.87428263° | 11, 22, 56, 61 |
| Half the maximum | 118.91730607° | 11, 22, 56, 61 |
| √2 / 10 | 118.94264073° | 11, 22, 56, 61 |
| 497/2792 | 118.96032306° | 11, 22, 56, 61, 57 |

The gold arm reaches **11, 2, 22, 57**. The blue arm reaches **56, 54, 61**. Each pivots about a fixed midpoint. The moving intersection is the bend. Gaps 2 and 54 always have some room left.

## A stronger test

Even a near winner has to use these seven. Every seven-hit bend turning at most 180° − arctan(9/5), about 119.054604°, uses exactly these rows. This holds even at zero clearance.

Choose **Two lines** to see gaps 23, 17 and 51 pull off a convincing imitation. Choose **Join them**. Both lines need to continue on both sides of the crossing. Cutting them there loses two contacts.

## What the checks cover

Lean and Rocq prove the formula, the matching finite construction, the unique winning set and bounds on how fast the answer can change at all rational widths. They also characterize every rational opening test over arbitrary nonempty families of widths. Taking the rational upper bounds of a real width gives a description that covers irrational inputs. The [continuous geometry argument](ARGUMENT.md#real-margins) connects that representation to ordinary real coordinates. The formal files compare integer products. The reported degrees are numerical.

[Lean](lean/TwoMidpoints.lean) · [Rocq](rocq/TwoMidpoints.v) · [Full proof inventory](MAP.md) · [Source observations](examples/70-32.csv)

## Unresolved

[Where does the first different seven appear?](NEXT.md)
