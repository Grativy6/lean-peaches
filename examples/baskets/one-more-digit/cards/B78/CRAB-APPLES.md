# B78 · The borrowed digit

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../borrowed-digit/MAP.md) · [Record](../../results/rows78.json)

## Can the newer print leave more room for doubt?

Fix the B78 times. Test zero through fourteen digits and ten one-tick changes.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Use polynomial coordinates and fraction-free elimination in the original axes. |
| [Rust](../../../borrowed-digit/reader/corners.rs) | Classify from an affine triangle and two extra points. |

**Shared inputs** · Same times and independent rounding. B76, B77 and B82 share the identical Rust corner program.

**Match** · 63 requests · 8 invalid · both orders and two builds.

A finer print can fall exactly on an old wall. Then both sides of a previously decided boundary are available again.

Change the first character of reply 1 and require the checker to identify that position. The correct first line is `3 0 36 0 988`.

**Boundary** · These readings replace the previous print. Retaining its constraints is the next experiment.

The experiment and theorem have separate evidence. See BorrowedDigitPrecisionLaw in the [statement inventory](../../../borrowed-digit/common/BorrowedDigit.terms).

[Original replay](../../results/original78.txt)

From one-more-digit run `python3 -B compare.py 78 --check`.

SHA-256 covers one compact ASCII JSON pair per line, raw request and expected response. A rejected request has a null response.

`8bc2a322205e16fb484931f395cfcd13c7c0bb9e4281b62b32b3175c0360adaf`
