# B85 · One motion

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../one-motion/MAP.md) · [Record](../../results/rows85.json)

## Can matching points move together through every crossing?

3,113,560 labeled crossings of the full grid. Test the original and shifts around both limits.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Reconstruct the event word from the number of vertical cuts passed by each horizontal cut. |
| [Rust](../../../one-motion/reader/events.rs) | Compare the two signed values at the next corner and choose the next crossing. |

**Shared inputs** · Shared grid, cut windows and two conics. Timing is separate from event order.

**Match** · 20 queries · 13 expected rejections · two orders and two builds.

Move the constant by −2,000,000. The first lost ordering is at event 1,872,909. One of the extra lines is doing work here.

Flip byte 1556780 counting from zero in reply 5 counting from one. The comparator has to locate the altered reply.

**Boundary** · The trace checks order. The continuous retiming theorem adds the matched instants under a free speed rule.

The program checks finite cases. Each theorem has its own inputs. See MotionEventsCountLaw in the [statement inventory](../../../one-motion/common/OneMotion.terms).

[Earlier programs](../../results/program85.txt) · [Integer and Rocq](../../results/paired85.txt) · [Lean real geometry](../../results/real85.txt)

From one-witness run `python3 -B compare.py 85 --check`.

The digest covers compact, ordered JSON pairs of requests and expected replies. See the reader for field order, lengths and payload digests.

`b714292dc4c6b67e6213b08f9015b410cfa644600287bc85b6d0d752b5f8f958`
