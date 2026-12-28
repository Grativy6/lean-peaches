# B79 · Two clocks, one ellipse

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../one-ellipse/MAP.md) · [Record](../../results/rows79.json)

## Can one ellipse explain the pooled thirteen and seventeen readings?

25 distinct ticks. Thirteen precisions per coordinate. Three scalings and changed labels.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Check rational incidence, positions and nearest reports. Rotate the ellipse witness at one tick at a time. |
| [Rust](../../../one-ellipse/reader/dials.rs) | Rebuild the pivot equations and compare homogeneous coordinates with integer remainders. |

**Shared inputs** · Same motion and supplied ellipse. The Rust dials share design and dependency versions with B80.

**Match** · 40 requests · 37 invalid · both orders and two builds.

All 650 coordinate comparisons match the reference reader. Each of the 25 cyclic substitutions is still on the ellipse. Every one fails the timing check.

Change the first character of reply 1 and require the checker to identify that position. The correct first line is `0 0 ==`.

**Boundary** · At twelve the original proof uses five anchor readings. The other points alone do not establish the exclusion.

The experiment and theorem have separate evidence. See OneEllipsePrecisionLaw in the [statement inventory](../../../one-ellipse/common/OneEllipse.terms).

[Original replay](../../results/original79.txt)

From one-more-digit run `python3 -B compare.py 79 --check`.

SHA-256 covers one compact ASCII JSON pair per line, raw request and expected response. A rejected request has a null response.

`84bb5ebf7ee48ab12a5eb631bdea45b17825c40b6c7cb26803d5457222dede3c`
