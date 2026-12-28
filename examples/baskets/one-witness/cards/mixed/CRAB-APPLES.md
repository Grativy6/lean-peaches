# B83 companion · One witness or two?

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../MAP.md) · [Record](../../results/mixed.json)

## Can two valid reports at the same instant require different answers?

One adjusted ellipse, all 49 precision pairings and an exact pair of overlapping cells.

| Reader | Method |
|---|---|
| [Python](../../voices.py) | Solve each row’s quadratic and count how many vertical events come before it. |
| [Rust](../../../one-witness/voices.rs) | Walk the grid from one corner sign to the next and project the crossing labels. |

**Shared inputs** · Shared equations and printing convention. The clock calibration and interval proof are separate.

**Match** · 38 queries · 6 expected rejections · two orders and two builds.

Only the x-at-five and y-at-six pairing reverses a visible crossing. At the selected instant both full reports fit separately. Their intersection misses the ellipse.

Flip byte 281204 counting from zero in reply 23 counting from one. The comparator has to locate the altered reply.

**Boundary** · This excludes a named rival. Other ellipses remain. A shared response is a stronger request than two separate responses.

The program checks finite cases. Each theorem has its own inputs. See two_visits_law in the [statement inventory](../../../one-witness/mix/inventory.json).

[Full comparison](../../MAP.md) · [Handoff](../../ENGINEERING.md)

From one-witness run `python3 -B voices.py mixed --check`.

The digest covers compact, ordered JSON pairs of requests and expected replies. See the reader for field order, lengths and payload digests.

`0811b74367f20a8262f7fd2fdb6e0a34306a4562c2c450df098263e74c5b7a9b`
