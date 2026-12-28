# B56 · One manual or two?

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../branch-manual/MAP.md) · [Record](../../results/rows56.json)

## Can two sites share one rule book after renaming drawers?

All ordered chains for allowances 4–10, every sorted legal manual and five named site pairs.

| Reader | Method |
|---|---|
| [Python](../../counts.py) | Enumerate compositions from scratch. Index sorted chain lengths, then match repeated lengths by occurrence and local offset. |
| [Rust](../../../branch-manual/drawers.rs) | Count suffixes by remaining sum, minimum part and odd parts. Build a translation from queues of matching chain starts. |

**Shared inputs** · Same reduction to chain profiles, order of equal copies and allowance convention.

**Match** · 11,103 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Moving the two-drawer chain from last to first preserves the manual. Matching individual statistics can still leave two different manuals.

Changing reply 11098 in memory must identify its position. The original answer is `same 0 3,4,5,6,7,8,9,10,11,1,2`.

**Boundary** · This comparison concerns the stated chain family. An actual office needs separate evidence of its layout.

Find CanonicalLaw in the [paired statements](../../../branch-manual/common/TwoPencils.terms).

[Original replay](../../results/original56.txt) · [Earlier check](../../../branch-manual/check.py)

With your shell in the-hidden-switch, run `python3 -B counts.py 56`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`1ef127484e8c5eddbb839093c168cf4d8318b81cc5103553210c4c6f10470a1a`
