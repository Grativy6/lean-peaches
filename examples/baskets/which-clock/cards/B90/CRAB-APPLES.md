# B90 · The clock has a face

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../clock-faces/MAP.md) · [Record](../../results/rows90.json)

## How many time digits separate the bend from this oval?

All fifteen crossings, clock precisions zero through nine, fixed tenths position display.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Find strict signs at the two boundaries of each nearest clock cell, using integer products. |
| [Rust](../../../clock-faces/reader/events.rs) | Bisect both displays against a two-billion-part sweep, then stamp each change. |

**Shared inputs** · Two specified curves, same clock scale, same label order.

**Match** · 16 queries · 6 expected rejections · two orders and two builds.

No stamp separates them through seven places. At eight the first split in time order is X1.

Flip byte 82 counting from zero in reply 1 counting from one. The comparator has to locate the altered reply.

**Boundary** · Testing one ellipse can exclude that rival. The proof covers the other allowed paths too.

The program checks finite cases. Each theorem has its own inputs. See ClockFacesMinimalLaw in the [statement inventory](../../../clock-faces/common/ClockFaces.terms).

[Earlier programs](../../results/program90.txt) · [Integer and Rocq](../../results/paired90.txt) · [Lean real geometry](../../results/real90.txt)

From which-clock run `python3 -B compare.py 90 --check`.

The digest covers the ordered compact JSON list of each request digest and expected response summary. Each release also records the digest over the actual reply summaries.

`9a0bd724f3f045ca0a8fc6504b727ac9348b6c57a65bbcf48020f8802bb8e448`
