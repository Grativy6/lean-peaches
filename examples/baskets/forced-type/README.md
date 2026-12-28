# The twelfth place

[Try the two reconstructions](index.html) · [Read one page](example.pdf) · [Argument](ARGUMENT.md) · [Replay](MAP.md)

**Twelve decimal places are necessary and sufficient** for the same five sunflower measurements, rounded independently in the original grid units.

At twelve places and every finer precision, every possible choice of one real point from each closed square determines a unique nondegenerate hyperbola. The coefficients can still change. It is the type of curve that has become certain.

## Two answers to one report

Keep nine coordinates fixed and change only the middle point’s y value.

| Compatible value | What the reader sees at eleven places | Unique conic |
| ---: | ---: | --- |
| −86.394703248043 | −86.39470324804 | Hyperbola |
| −86.394703248044 | −86.39470324804 | Ellipse |

Both sets lie strictly inside every report from zero through eleven places. They differ by one trillionth of one grid unit. The exact underlying trajectory is unchanged.

## Try it

1. Choose **Position B**, then **Position A**. The report stays put while the last hidden digit changes.
2. Look at **Try every corner**. At eleven places 667 placements yield hyperbolas and 357 yield ellipses. At twelve all 1,024 corners yield hyperbolas.
3. Read [the interior argument](ARGUMENT.md#why-the-interior-is-safe). It works even if we double the side of the twelve-place squares. It also covers all finer reports without assuming that consecutive rounding boxes nest.

These observations are the five optimal bend positions at 0%, 25%, 50%, 75% and 100% of maximum clearance in the same simulated sunflower. A grid unit is one rounding square’s original side, or 0.001 of the disk radius. The answer depends on that unit, the sample times and the rounding rule.

[Lean](lean/Precision.lean) · [Rocq](rocq/Precision.v) · [Rocq on real coordinates](rocq/RealPlane.v) · [Verification](results/Verification.txt)

## Unresolved

[Could a different set of five observation times save a digit?](NEXT.md)
