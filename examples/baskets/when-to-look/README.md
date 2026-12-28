# When to look

[Try the schedules](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md) · [Proof map](MAP.md)

**Five readings at eleven decimal places can force a hyperbola.** Use the same endpoints and move the three interior readings.

| Reading | Fraction of maximum clearance | Reported x | Reported y |
| --- | ---: | ---: | ---: |
| P | 0% | 844.03836646411 | −86.62065094242 |
| Q | 12.5% | 844.17632971072 | −86.56416669761 |
| R | 44.4% | 844.52859794477 | −86.42001081360 |
| S | 82.8% | 844.95299985709 | −86.24646597074 |
| T | 100% | 845.14322238744 | −86.16872682074 |

Each fraction is a position on the clearance control. The maximum clearance is 497/2792 of an original rounding square’s side. The coordinates use the original grid units. One grid unit is 0.001 of the simulated sunflower disk radius.

At these exact times, every possible choice of one point from each of the five closed rounding squares determines a unique, nondegenerate hyperbola. The result survives all finer decimal precisions. Ten places still allow an ellipse as well as a hyperbola. Thus eleven is sharp **for this schedule**.

## Try it

1. Choose **Even steps**. At eleven places there are 357 ellipse examples among the corners.
2. Choose **Proved schedule**. All 1,024 corners give hyperbolas, and the paired proof covers all interiors and edges.
3. Choose **+1 tick**. Moving only 44.4% to 44.5% restores four ellipse corners. A separate witness is strictly inside all five squares.
4. Choose **10⁻¹⁴ early**. Even this change to the normalized third time can alter one reported coordinate and let an ellipse back in.

The much smaller time shift is a specific counterexample. It leaves open the exact timing tolerance. The search used the known formula to plan the observations. It supplies a test of information retained by the five readings, with no claim that executing this schedule would be easy on physical equipment.

[Lean](lean/Timing.lean) · [Rocq](rocq/Timing.v) · [Standard reals](rocq/RealTiming.v) · [Search](data.py)

## Unresolved

[Can we keep the saved digit if the observation times are uncertain too?](NEXT.md)
