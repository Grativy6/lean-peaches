# Forty-four in a row

## About this study

23 December 2026 · Christopher D. Pang with Hearthline · Room A. [Slide along the two blocks](intervals.html) · [Proof](EveryInterval.lean) · [Checks](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md#consecutive-allowances) · [Study](README.md).

Averages can conceal very different stretches. Each allowance k gives a polynomial \(k!\sum_{i=0}^k\binom Ti\). Say it is **full** if it has k distinct roots in the 2-adic integers. We look for runs of consecutive full allowances and runs with a loss of at least two at every step.

| Question | Answer | Evidence |
| --- | --- | --- |
| Can 45 consecutive allowances all be full? | No. Every 45 include a loss of at least two. | Lean |
| Can 44 be full? | Yes in the checked block 6,063 through 6,106. | Three finite calculations |
| Can every member of a block lose at least two? | Yes for any prescribed finite length. | Lean |
| How many can be lost at each step? | Any prescribed lower bound, even when the fraction missing must stay below any fixed positive tolerance. | Lean |

## Why 45 is enough

At address 10 and depth 7, the [direct split rule](StripeOrigin.lean) gives a loss on exactly six remainders modulo 128. See the distances around one period.

| Remainder | 14 | 27 | 46 | 91 | 110 | 123 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Distance to next loss at this split | 13 | 19 | **45** | 19 | 13 | 19 |

From any starting point the wait is at most 44, including the turn from 123 to 142. [every_forty_five](EveryInterval.lean) transfers that drop in local degree to the root count. Other splits can shorten the wait.

## Two windows with the same seven low bits

The earlier block starts at 46. The second starts at \(46+47\cdot128=6062\). Both include the two edges where address 10 guarantees a loss. Look at the 44 positions strictly inside.

| k | Low seven bits | Path after the transfer, starting at depth 8 | Final root count |
| ---: | --- | --- | ---: |
| 59 | 0111011 | 138 → 138, separates | 59 |
| 6,075 | 0111011 | 138 → 394, separates | 6,075 |
| 78 | 1001110 | 138 → 138 → 138, loses two | 76 |
| 6,094 | 1001110 | 138 → 394 → 906 → 906 → 906, separates | 6,094 |

Separation answers the local question only. Another branch can lose places. For the full count the [replay](interval_check.py) visited every required disk in the later block including both edges.

* [Integer local degrees](disks.cpp) used 560,654 disk visits. The maximum depth was 24. The only drops were at the two edges, both at address 10 and depth 7.
* The original [binomial branch test](../claim-window-roots/survey.cpp) made 15,223,208 visits with zero unresolved nodes. Its largest accepted order was 60 at k = 6,094. The script raises the survey’s input guard from 4,096 to 6,107 in memory for this test. Both values have the same highest binary digit position. The source on disk stays unchanged.
* The [pruned calculation](prune.py) used 35,856 visits with 120 bits of precision. This third check uses the same degree principle as the first. It also agrees on both drops.

The [46 saved rows](../../receipt-archives/2026-12-22-room-a-stripes/interval-check.json) record all three counts by equality at each k, both complete walk sizes and all unresolved counts. The [earlier census](../../receipt-archives/2026-12-22-room-a-stripes/counts.txt) supplies the first window. The [browser test](intervals_reader.cjs) checks the four paths against the [recorded transfers](../../receipt-archives/2026-12-22-room-a-stripes/frontier-check.json). Sharpness at 44 uses this finite evidence. The universal guarantee at 45 stands independently.

## Why the opposite kind of run can be arbitrarily long

For each finite set of positive-slope affine forms \(u_i x+v_i\) with natural coefficients, choose any lower bounds \(2h_i\) on the deficits. Even after fixing \(x\equiv a\pmod m\), \(m>0\), [simultaneous](EveryInterval.lean) gives a subprogression of x on which every bound holds together.

For one form the image of \(a+mt\) is \(ua+v+um t\). [Subprogression](NoPeriod.lean) gives a losing residue \(z\bmod d\) inside this image class, with \(um\mid d\). Take a representative above \(ua+v\). It has the form \(ux_0+v\) for some \(x_0=a+mt\). Every \(x\equiv x_0\pmod d\) keeps the original congruence and sends its image into the losing class. Repeat for each form, refining the input progression each time. No independence assumption enters.

Take the forms \(x+j\) for \(0\le j<L\). This gives as many consecutive losses as desired on a whole progression of starts. By the [vanishing fraction theorem](RootDensity.lean) we can move far enough along it that the fraction of roots missing at every position is below any prescribed positive tolerance. This is [losing_blocks](EveryInterval.lean). The starting points can be arbitrarily far out in any prescribed progression.

For example, the theorem guarantees stretches as long as 44 in which **every** allowance loses at least four roots, even starting with the same low seven bits as 6,063. This is an existence statement. It gives no small example. Having a small missing fraction at each allowance is compatible with seeing losses at 100% of the allowances in a chosen block.

## Unresolved

The full 44 counts are outside the kernel replay. No minimality of the starting point 6,063 is claimed. Whether full 44-blocks recur arbitrarily late remains open here. The existence proof for the losing blocks gives no practical search bound. The [ordinary lower bound](SHARE.md) concerns initial intervals, while these extreme examples allow the starting point to vary.
