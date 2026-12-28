# B75 · The bend’s trace

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../bend-trace/MAP.md) · [Record](../../results/rows75.json)

## Can we tell those fields apart from the joint alone?

The same 63 fields and 1,001 settings. Compare both coordinates with a common reduced denominator.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Solve the two pivot equations and substitute back. |
| [Rust](../../../bend-trace/arms.rs) | Intersect two lines from their corner points using determinants. |

**Shared inputs** · Both keep the same four anchors. The comparison uses only the joint trajectory.

**Match** · 74 queries · 11 invalid. Two builds · queries in both orders · changed reply located.

All 63 fields give one identical reply about the joint, even with different lists of gaps touched.

Changing reply 2 in memory must identify its position. A sample from that request is `[500, 213023964581599, -21790610895383, 252221607068]`.

**Boundary** · Agreement on a path cannot certify a hit list. The hyperbola statement uses the stated geometric model.

Find ArcLaw in the [paired statements](../../../bend-trace/common/Hyperbola.terms).

[Original replay](../../results/original75.txt) · [Earlier check](../../../bend-trace/check.py)

With your shell in same-gaps, run `python3 -B compare.py 75`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`e8a327fadf9d5463711078ea9e66f690006a15c2857d19f8d5354759024980c8`
