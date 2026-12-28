# Two histories and a damaged packet

[Field desk](index.html) · [Proof sources](MAP.md) · [Exact crossing reader](arc.py)

## The model we are buying

Reuse the real motion model from [One faded change](../one-faded/ARGUMENT.md). Over normalized clearance time t in [0,1], both coordinates rise strictly. The functions x = P/D and y = Q/D use a common positive denominator and each polynomial has degree at most two. A degenerate line counts as an alternative. We shift the origin by subtracting 844 from x and adding 87 to y. Each recorded event is the change at a specified threshold w/20. The horizontal w values are odd from 1 through 21. The vertical ones are 9, 11, 13, 15.

An event has an exact time or never occurs. Round each occurrence to the nearest tick on a clock with n decimal places. Either nearest answer is legal at a tie. At an omitted label we learn nothing. A replacement can put an arbitrary value in one printed slot while preserving its address.

Ask whether **every** candidate compatible with some delivered packet that is also compatible with the reference must draw a proper hyperbola. Other packets may deserve different answers. This is a guarantee against the ambiguity of a specific reference, without a promise that any two arbitrary paths can be distinguished.

## Why one unknown mistake costs two losses

Give two candidate accounts a and b replacements respectively. If they can produce the very same packet, cross out the positions that either account says went wrong. At most a + b disappear. The remaining positions allow a common honest reply.

Conversely, if deleting at most a + b positions makes common replies possible, split the deleted positions into two sets of sizes at most a and b. On each deleted position, send an honest answer from the account that did not spend a replacement there. On the others use a shared answer. Now both histories can produce one identical packet. This works even when a timing tie permits multiple replies.

This is [BadValue.common_iff](lean/BadValue.lean) and the geometric bridge [Delivered.robust_law](rocq/Delivered.v). A visible blank removes one known position. A single hidden replacement on either account means a + b = 2.

## Why every cheaper plan fails

Write r for the number of arbitrary deletions we must withstand. Let x be the total number of horizontal slots and let k be the smallest number of copies of any vertical label, counting a missing label as zero.

1. By [All four](../all-four/ARGUMENT.md), no unspoiled record suffices below eight places. Repeated labels cannot repair the ambiguity because the same shared answer remains possible. We also need at least three distinct horizontal labels after deletions, so x ≥ 3 + r.
2. Through eleven places every vertical label is essential. Each must appear at least r + 1 times. The total is at least 7 + 5r. We can attain this by sending 3 + r distinct x labels and each y label r + 1 times.
3. At twelve or more places even the full horizontal set cannot save two missing vertical labels. Every pair of vertical multiplicities must add to at least r + 1. If k ≤ r we can erase that entire label and still remove r − k x slots. The three-y obstruction requires at least five remaining horizontal slots. The proof handles each possible missing y. Thus x ≥ 5 + r − k in this case.

For r = 0, three x and all four y cost seven. Omitting a y already requires five x and the remaining three y. For r = 1, k = 0 costs at least six x and six y. A single copy of the least frequent y needs five x and four y. Larger k only costs more. For r = 2, k = 0 needs seven x and nine y. When k = 1 the other three y labels cost at least two each, giving six plus seven. When k = 2 the price is at least five plus eight. Larger k costs more again.

The winning high-precision design takes X1, X3, X5, X8 and X11. For r = 1 or 2 use r copies of each y. If losing a y takes the entire deletion budget, all five x remain and the [B93 survival theorem](../one-faded/lean/Survival.lean) applies. Otherwise all four y and at least three x remain. This earns nine or thirteen. The lower bounds allow repeated x as well as repeated y.

## A line with every crossing intact

Use the exact x of the reference. In shifted coordinates set

~~~text
y = (408852354077569730488418 x + 363898654518679815477787) / 10^24.
~~~

It passes the last two y thresholds within the same clock cells as the reference for all eight precisions **tested**, 8 through 15. At twelve places the four times in ticks are

| Axis change | Reference | Line |
|---|---:|---:|
| Y1 | 156350375109 | 156037876581 |
| Y2 | 377639585578 | 377535469312 |
| Y3 | 598916371742 | 598916371742 |
| Y4 | 820180683318 | 820180683318 |

[The exact check](inspect_packets.py) uses integer signs on both sides of the cells, positive denominator, strict increase and a determinant. The table is a finite witness. The [universal proof](lean/ThreeBudgets.lean) does not extrapolate this line to finer clocks.

## One source, many copies

When a damaged original is subsequently copied, each copy faithfully carries the mistake. If two accounts already meet before a deterministic transformation, feeding the transformation that same input gives the same output. An injective transformation also preserves all distinctions, so the original budget is exactly the right price **before** it. With at most one reading per y label there is no one-fault guarantee at any precision, regardless of what the receiver computes from those sources alone. See [Upstream](origin/lean/Upstream.lean).

Neither the proof nor the example assumes a probability distribution. Several lines drawn from a single sensor can still share a physical fault. Deciding where faults really enter a device requires evidence about that device.
