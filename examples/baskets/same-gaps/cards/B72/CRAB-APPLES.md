# B72 · Room to spare

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../room-to-spare/MAP.md) · [Record](../../results/rows72.json)

## How small can the full side get while a line still reaches four?

113 valid inputs. Price a quartet, or a triple on the short inputs. Compare reduced fractions.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Use triple lower bounds, then minimize the envelope of ordered differences. |
| [Rust](../../../room-to-spare/strip.rs) | Sweep normals from pairs and axes, minimizing a sorted window. |

**Shared inputs** · Same input coordinates, fixed axes and equal widths. Neither method prices a turn here.

**Match** · 120 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

The first four fit at 899/1396. That leaves 497/2792 on each side of a unit cell.

Changing reply 1 in memory must identify its position. A sample from that request is `899/1396`.

**Boundary** · Finding the best strip prices one arm. The seven-site claim also needs its matching second arm.

Find WidthLaw in the [paired statements](../../../room-to-spare/common/Clearance.terms).

[Original replay](../../results/original72.txt) · [Earlier check](../../../room-to-spare/check.py)

With your shell in same-gaps, run `python3 -B compare.py 72`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`cdd18e11507c1bf604c2276b6538fec82ab9453f16afdb796e63f074e82e0e11`
