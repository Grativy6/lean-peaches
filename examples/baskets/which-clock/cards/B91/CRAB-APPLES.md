# B91 · Seven changes

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../seven-changes/MAP.md) · [Record](../../results/rows91.json)

## Do the two slope estimates give the promised curvature bounds?

All triples on regular grids with two through sixteen intervals. Both coordinates.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Cancel the time difference symbolically. Use rational arithmetic for the exact slope change. |
| [Rust](../../../seven-changes/reader/knots.rs) | Evaluate the pivot endpoints. Round secants down to millionths and bracket their difference. |

**Shared inputs** · The reference has one shared quadratic denominator. The grid is in normalized clearance time.

**Match** · 22 queries · 7 expected rejections · two orders and two builds.

Every tested secant pair fits its bound. The proof uses the estimates to help rule out a line through the selected boxes.

Flip byte 23 counting from zero in reply 1 counting from one. The comparator has to locate the altered reply.

**Boundary** · The grid is finite. The real theorem decides whether any choice of at most six events could suffice.

The program checks finite cases. Each theorem has its own inputs. See SevenChangesMinimumLaw in the [statement inventory](../../../seven-changes/common/SevenChanges.terms).

[Earlier programs](../../results/program91.txt) · [Integer and Rocq](../../results/paired91.txt) · [Lean real geometry](../../results/real91.txt)

From which-clock run `python3 -B compare.py 91 --check`.

The digest covers the ordered compact JSON list of each request digest and expected response summary. Each release also records the digest over the actual reply summaries.

`b36ab9e89357aca265e0b141017aeed6f0bb4e173ef7d761bf0b2817bdc499e1`
