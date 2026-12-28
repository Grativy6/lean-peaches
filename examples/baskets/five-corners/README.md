# Five corners

[Try the two paths](index.html) · [One page](example.pdf) · [Argument](ARGUMENT.md) · [Replay](MAP.md)

**How gently can we turn while still reaching seven gaps at their maximum common clearance?**

The gentlest turn is **180° − arctan(419471661 / 232137350)**, or approximately **118.9603230574°**. The arctangent is in degrees. The turn measures the change in heading while traveling along the seam. Straight ahead costs zero.

| Starting point | Common margin as a share of the original side | Travel turn | Corner contacts |
| --- | ---: | ---: | --- |
| Gentlest without an inset | 0 | 118.8742826315° | 11, 22, 56, 61 |
| Earlier full-margin example | 497/2792 | 118.9807598565° | 11, 22, 57 |
| Gentlest at full margin | 497/2792 | **118.9603230574°** | **11, 22, 57, 56, 61** |

Full clearance costs 0.0860404259° in extra turn. That saves 0.0204367991° from the earlier example, about 19.19% of the extra turn. The same seven rows work throughout.

## Try it

1. Choose **Previous**. The gold arm is already fixed. The blue arm has a little room at both ends.
2. Choose **Gentlest**. Rows 56 and 61 touch opposite corners of their allowed squares. The hinge is now uniquely determined.
3. Choose **Go farther**. Both contacts disappear at once on the displayed path.
4. In **Grow the margin**, watch row 57 join the other four corner contacts exactly at the last step.

The paired proofs allow a free joint and either order of the arms. They cover every choice of seven of the 62 rounded positions in the same two-disk simulation. The winning joint is outside the shared lens. Numerical drawings use the original 70% overlap, 32° relative rotation, and 377 sites per disk.

[Lean](lean/FiveCorners.lean) · [Rocq](rocq/FiveCorners.v) · [Exact coordinates](examples/five.json) · [Input table](examples/70-32.csv)

## Unresolved

[What would change if the two arms could share a third segment?](NEXT.md)
