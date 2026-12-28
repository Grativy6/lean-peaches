# B84 · The same point

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../same-point/MAP.md) · [Record](../../results/rows84.json)

## Can one point answer all the displays at once?

903,853 common-grid rows, the second ellipse and changes to its constant.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Check the critical integer slack on both sides of the parent root. |
| [Rust](../../../same-point/reader/rows.rs) | Compute both column indices by bisection. Send every matching row or the first disagreement. |

**Shared inputs** · The same fine lattice is used, including walls no display requests.

**Match** · 20 queries · 13 expected rejections · two orders and two builds.

The row comparison survives integer shifts from −1,444,300 to 703,982 inclusive. The unshifted proof gives a simultaneous point at every time.

Flip byte 3615412 counting from zero in reply 5 counting from one. The comparator has to locate the altered reply.

**Boundary** · Failing a test at an extra grid line can leave the actual decimal readings unchanged.

The program checks finite cases. Each theorem has its own inputs. See SamePointSharedLaw in the [statement inventory](../../../same-point/common/SamePoint.terms).

[Earlier programs](../../results/program84.txt) · [Integer and Rocq](../../results/paired84.txt) · [Lean real geometry](../../results/real84.txt)

From one-witness run `python3 -B compare.py 84 --check`.

The digest covers compact, ordered JSON pairs of requests and expected replies. See the reader for field order, lengths and payload digests.

`cd7459a2442ee715fd882d3754fc687f2fdadbde2996189a6758ceb3f88e21a7`
