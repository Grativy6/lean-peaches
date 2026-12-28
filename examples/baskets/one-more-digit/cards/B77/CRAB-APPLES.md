# B77 · When to look

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../when-to-look/MAP.md) · [Record](../../results/rows77.json)

## Can changing only the observation times save one digit?

Fixed endpoints, three chosen interior times, four nearby clocks, two orders.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Recover the five points by integer polynomials and eliminate their equation. |
| [Rust](../../../when-to-look/reader/corners.rs) | Map the first three points to an affine basis and classify by the remaining rows. |

**Shared inputs** · Both read the same centers. The corner program is shared with B76, B78 and B82.

**Match** · 51 requests · 8 invalid · both orders and two builds.

The planned 44.4% reading works. Replacing it with 44.5% gives four ellipse corners among 1,024 placements.

Change the first character of reply 1 and require the checker to identify that position. The correct first line is `3 0 36 0 988`.

**Boundary** · A good schedule is a construction. The smallest tolerable change of time is a different question.

The experiment and theorem have separate evidence. See TimingSharpLaw in the [statement inventory](../../../when-to-look/common/Timing.terms).

[Original replay](../../results/original77.txt)

From one-more-digit run `python3 -B compare.py 77 --check`.

SHA-256 covers one compact ASCII JSON pair per line, raw request and expected response. A rejected request has a null response.

`c67c550132671b017cdbf71b01cc6230459995a8070f5b70fc0c5b963b695c71`
