# B87 · The sixth point

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../sixth-point/MAP.md) · [Record](../../results/rows87.json)

## How many choices of six marks rule out every nonzero quadratic?

Seven arrangements. All 46,656 ordered tuples in each, including repetitions.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Count distinct sites, test collinearity and compare products of pairs of lines. |
| [Rust](../../../sixth-point/reader/rows.rs) | Compute the rank of each evaluation matrix by integer elimination with row swaps. |

**Shared inputs** · Same six offsets, positive steps and order of choices. The price proof admits real coordinates.

**Match** · 14 queries · 7 expected rejections · two orders and two builds.

One common stencil gives 720 rank-six choices. Move one center one step and it rises to 1,920. The lower bound works even for different steps.

Flip byte 23328 counting from zero in reply 1 counting from one. The comparator has to locate the altered reply.

**Boundary** · The seven numerical layouts are examples. The factorial proof establishes the floor, with equality on identical stencils.

The program checks finite cases. Each theorem has its own inputs. See SixthPointExactLaw in the [statement inventory](../../../sixth-point/common/SixthPoint.terms).

[Earlier programs](../../results/program87.txt) · [Integer and Rocq](../../results/paired87.txt) · [Lean real geometry](../../results/real87.txt) · [Sharp 720](../../results/counts.txt)

From one-witness run `python3 -B compare.py 87 --check`.

The digest covers compact, ordered JSON pairs of requests and expected replies. See the reader for field order, lengths and payload digests.

`245ecd6a4620976f428ebdb451d5d3654bd03276c4ef70f0f5b71dcd54fbb5f5`
