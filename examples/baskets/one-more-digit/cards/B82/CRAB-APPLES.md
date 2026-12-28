# B82 · One corner

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../one-corner/MAP.md) · [Record](../../results/rows82.json)

## Does every clock benefit from the same number of decimals?

Clocks for seven, eight and nine. Test reports through fourteen places, both point orders and five geometric controls.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Eliminate the conic coefficients in actual grid units. |
| [Rust](../../../one-corner/reader/corners.rs) | Build an affine chart and return all corner labels in bit order. |

**Shared inputs** · B76, B77 and B78 share this Rust classifier. Clock choices and bit numbering are shared.

**Match** · 103 requests · 8 invalid · both orders and two builds.

Each chosen clock forces a hyperbola at its own precision. Other single prints below twelve leave a rival. Keeping the old wall choices changes that answer.

Change the first character of reply 1 and require the checker to identify that position. The correct first line is `3 0 36 0 988`.

**Boundary** · The proof controls interior points with signed intervals. The finite corner check alone cannot do so.

The experiment and theorem have separate evidence. See OneCornerPrecisionLaw in the [statement inventory](../../../one-corner/common/OneCorner.terms).

[Original replay](../../results/original82.txt)

From one-more-digit run `python3 -B compare.py 82 --check`.

SHA-256 covers one compact ASCII JSON pair per line, raw request and expected response. A rejected request has a null response.

`6dd62d3be1588691ab1ee55e4fdce9ee16975a101e241b093640b90b692007e1`
