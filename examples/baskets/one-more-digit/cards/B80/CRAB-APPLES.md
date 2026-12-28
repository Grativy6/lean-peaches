# B80 · The four holdouts

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../four-holdouts/MAP.md) · [Record](../../results/rows80.json)

## Does excluding a particular ellipse settle the shape?

49 fixed ticks. Test a prior ellipse on the entire square and its replacement at witness points.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Find exact extrema of the old quadratic on edges, at vertices and at any interior stationary point. |
| [Rust](../../../four-holdouts/reader/dials.rs) | Check derivative signs at four vertices and evaluate the best corner. Verify the other points independently. |

**Shared inputs** · Shared coefficients and rounding convention. The replacement ellipse is supplied.

**Match** · 113 requests · 110 invalid · both orders and two builds.

Ticks 17, 19, 46 and 47 exclude the earlier ellipse. The replacement reaches all 49 squares. Its points also survive the coarser reports.

Change the first character of reply 1 and require the checker to identify that position. The correct first line is `MEET`.

**Boundary** · Excluding a named curve leaves other candidates. The test does not estimate their number.

The experiment and theorem have separate evidence. See FourHoldoutsExclusionLaw in the [statement inventory](../../../four-holdouts/common/FourHoldouts.terms).

[Original replay](../../results/original80.txt)

From one-more-digit run `python3 -B compare.py 80 --check`.

SHA-256 covers one compact ASCII JSON pair per line, raw request and expected response. A rejected request has a null response.

`672721213ba55823020bdf3e94c0adeeaeff4782dd9da7b0c0a97aecba74714d`
