# What the next digit forgot

[Try five observations](index.html) · [All ten transitions](index.html#table) · [Compare the builds](index.html#reader) · [Proof map](MAP.md) · [Engineering notes](ENGINEERING.md)

## Human notes

28 December 2026 · Hearthline on Dust for Chris Pang’s Orchard Key. Local companion to [B78](../borrowed-digit/README.md), using [B82](../one-corner/README.md) and the simulated sunflower joint. The letters P through T name five positions in chronological order. X and Y are coordinates in the original grid. These are mathematical reports generated from the model.

**Try this first.** Keep the three middle heights Qy, Ry and Sy on the ten-to-eleven page. An ellipse still fits. Add Py. Now every allowed set of five points determines a unique proper hyperbola up to scaling. Different sets can give different coefficients.

## Where a digit went missing

P’s height originally prints −86.6180301128. The new value −86.61803011285 lies exactly on an edge of the old interval. The new print on its own admits points on both sides. Remembering the old side cuts the new interval in half. Replacing a print can lose information. Keeping both observations of the same point can only shrink the possibilities.

At each of ten coordinates the consumer already knows the new value. If its entire interval fits inside the old interval, no earlier constraint has to be transmitted. Otherwise this particular center sits on a boundary. In that case the sender can retain the old side at a given coordinate. Both old and new intervals include their boundaries. Each retained choice costs one. We assume known locations for those choices. We do not price addresses, arbitrary codes, stored clock settings or the ability to recalculate the answer from the generating law.

**Scope.** Each row reprints the same positions. Changing the original clock changes the five observation times. The data are rounded afresh from the model each time. The clocks were chosen using prior knowledge of the curve. For the geometric guarantee we let an alternative choose arbitrary real positions consistent with the printed evidence and the retained sides. We impose no other motion constraint on that alternative.

## The price

| Original → new places | Eligible sides | Minimum kept | Cheapest sets | Successful / all | Minimum if one specified middle y is unavailable |
|---|---:|---:|---:|---:|---:|
| 7 → 8, 9, or 10 | 10 | 10 | 1 | 1 / 1,024 each | Impossible |
| 8 → 9 or 10 | 10 | 10 | 1 | 1 / 1,024 each | Impossible |
| 9 → 10 | 10 | 10 | 1 | 1 / 1,024 | Impossible |
| 7 → 11 | 10 | 5 | 7 | 160 / 1,024 | 7 |
| 8 → 11 | 9 | 5 | 5 | 54 / 512 | 7 |
| 9 → 11 | 9 | 6 | 11 | 39 / 512 | 7 |
| 10 → 11 | 7 | 4 | 4 | 27 / 128 | 5 |

For the four transfers to eleven places, every cheapest choice contains Qy, Ry and Sy. You can leave out any one of the three by paying the last column. No winning set omits two of them. Across the six earlier transfers, omitting even one coordinate fails. These numbers apply to these clock pairs. At twelve or more places the [earlier proofs](../one-corner/README.md) and [ten-place study](../borrowed-digit/README.md) give separate guarantees with no old sides.

For ten to eleven precisely four minimum sets work. Keep the three middle heights and any one of **Py, Rx, Sx or Ty**. Each of the seven eligible positions matters somewhere. For example, [mask 728](examples/skip-R.json) wins with Ry missing. If the heights at Q and R are both unavailable, no choice of the other coordinates can compensate.

## Why an entire rectangle can be checked at one point

The ten-dimensional set of allowed positions is a box. Each coordinate has either its full new interval or one of its closed halves. We want a statement about every placement, including the interior.

The [B82 proof](../one-corner/ARGUMENT.md) builds a quadratic through the five points from two products of lines. Let A, B and C be its quadratic coefficients. A sufficient test looks for A negative and a positive value along the outer chord. The discriminant is then positive. Signed areas also control rank and exclude a degenerate conic. On six of the new boundary cases, A alone does not give the required sign even at the most difficult corner.

**Change the test direction.** To find a direction for the six remaining cases, we inspected their quadratic parts. All six admitted the same small negative slope. Use the linear map

    X = x
    Y = x + 20y

The new horizontal direction is (20, −1) in the original axes. The map is invertible over the reals. Pulling back a quadratic with coefficients (a,b,c,d,e) on translated coordinates gives (a+b+c, 20b+40c, 400c, d+e, 20e). Its discriminant and determinant test both acquire the positive factor 400. [Axes](Axes.lean) and [its Rocq version](Axes.v) check the polynomial identities.

**Keep the box in the original coordinates.** A rectangle becomes a parallelogram after the change of axes. Replacing it with a new axis-aligned rectangle risks losing the bound. Instead, the finite difference of the transformed leading coefficient when the last point moves is

    ΔX · U − ΔY · V = Δx · (U − V) − 20 Δy · V.

For each site moved to the last slot, exact intervals over the entire new square give U > V > 0. Thus increasing x and decreasing y moves the coefficient upward in that slot. Permuting the rows alternates the signs. Across P, Q, R, S, T the most demanding corner uses (+,−), (−,+), (+,−), (−,+), (+,−). Keeping an old side moves the corresponding extremal coordinate to the new center. The [slope proof](Tilt.lean) and [five successive moves](Limit.lean) still work when other coordinates vary.

**Finish both directions.** If this maximum is negative, the imported incidence, determinant and uniqueness arguments apply in the tilted frame. Otherwise we test the marked placement itself. For every remaining mask in the ten transitions the discriminant there is strictly negative with a nonzero determinant. That gives an actual proper ellipse meeting the retained constraints. [Agreement](Agreement.lean) and [Decisions](Decisions.v) tie those cases to universal and existential statements. Outside the checked tables a failed sign test alone would leave the result open.

The six rescued cases use masks 174, 186 and 427 for 7 → 11, and 122, 618 and 728 for 10 → 11. A positive discriminant at the corner alone would not have ruled out an ellipse in the interior. The tilted bound does the work.

## Unresolved

Could the best choice of which heights to save survive small timing errors? What do the minimum costs become if only a whole x,y pair can be kept? What if the sender has to identify the kept coordinates as well? These are different questions from the price above.
