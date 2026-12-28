# B81 · The first slip

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../first-slip/MAP.md) · [Record](../../results/rows81.json)

## Which print changes first when the clock slips?

Test both directions on ten coordinates. Probe both sides of each integer clock boundary in steps of 10⁻³³.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Binary search the printed-value transitions using the expanded rational trajectory. |
| [Rust](../../../first-slip/reader/times.rs) | Intersect the pivot lines in homogeneous integers and round with signed remainders. |

**Shared inputs** · Same time scale and first five requested times. Both reject ties on the sampled readout.

**Match** · 220 requests · 10 invalid · both orders and two builds.

Moving the last time earlier by 18,873,031,171,443,297,070 units of 10⁻³³ changes the report. The preceding step still agrees.

Change the first character of reply 1 and require the checker to identify that position. The correct first line is `8440383664641 -866206509424`.

**Boundary** · The finite bracket uses the stated grid. The original proof identifies the continuous threshold and its tie rule.

The experiment and theorem have separate evidence. See FirstBoundaryRootLaw in the [statement inventory](../../../first-slip/common/FirstSlip.terms).

[Original replay](../../results/original81.txt)

From one-more-digit run `python3 -B compare.py 81 --check`.

SHA-256 covers one compact ASCII JSON pair per line, raw request and expected response. A rejected request has a null response.

`85fff194de59754ca662f52fb378a29623849c8008bb344bf98fbd1f8dc8b762`
