# B88 · The price of time

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../price-of-time/MAP.md) · [Record](../../results/rows88.json)

## Where does a coordinate change its printed value?

Four position grids, integers through thousandths. Compare every jump on a billion-part sweep.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Solve a polynomial at each half step with an integer square root. Check both sides of the crossing. |
| [Rust](../../../price-of-time/reader/events.rs) | Bisect on the original pivot construction. Print the last grid index below each change. |

**Shared inputs** · Same reference, thresholds, sweep and rounding convention.

**Match** · 10 queries · 6 expected rejections · two orders and two builds.

The tenths display changes eleven times along x and four times along y. At thousandths there are 1,557 changes.

Flip byte 16 counting from zero in reply 1 counting from one. The comparator has to locate the altered reply.

**Boundary** · The full-motion theorem uses synchronized displays at every real time. These integer bins alone offer less.

The program checks finite cases. Each theorem has its own inputs. See PriceOfTimeParentLaw in the [statement inventory](../../../price-of-time/common/PriceOfTime.terms).

[Earlier programs](../../results/program88.txt) · [Integer and Rocq](../../results/paired88.txt) · [Lean real geometry](../../results/real88.txt)

From which-clock run `python3 -B compare.py 88 --check`.

The digest covers the ordered compact JSON list of each request digest and expected response summary. Each release also records the digest over the actual reply summaries.

`0f486faa99a047d51456d4fc17dd74e969b16759bcd62e87c8683cc75dc9391c`
