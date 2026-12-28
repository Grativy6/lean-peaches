# B73 · Five corners

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../five-corners/MAP.md) · [Record](../../results/rows73.json)

## Which second arm can still turn far enough?

Eight fields at two widths when a quartet is unique. Compare eligible triples and all steepest ties.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Bound the slope directly from ordered differences, after a triangle screen. |
| [Rust](../../../five-corners/aperture.rs) | Bound a normalized normal component using integer products. |

**Shared inputs** · Same quartet test and same allowed slope range from 0 through 439/395.

**Match** · 15 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

On the original field 16 triples qualify at full width. Seven remain at 899/1396. Rows 54, 56 and 61 win both times.

Changing reply 1 in memory must identify its position. A sample from that request is `['maximum 4 1', 'quartet 144115188080052228', 'width 1396 1396 triples 30856 feasible 16', 'slope 439 395', 'trio 54 56 61', 'width 899 1396 triples 30856 feasible 7', 'slope 612347 551917', 'trio 54 56 61']`.

**Boundary** · A slope test alone leaves the position of the joint to check.

Find ScreenLaw in the [paired statements](../../../five-corners/common/FiveCorners.terms).

[Original replay](../../results/original73.txt) · [Earlier check](../../../five-corners/check.py)

With your shell in same-gaps, run `python3 -B compare.py 73`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`37ee06ff16edc46dff5e273daa0d86a2211287a00788d953124a6f89f8dd5f45`
