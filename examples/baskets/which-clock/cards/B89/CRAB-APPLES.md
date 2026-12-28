# B89 · Which eight?

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../which-eight/MAP.md) · [Record](../../results/rows89.json)

## How many groups of eight exact values could recover the motion?

Every x and y split of lengths one to sixteen in grouped order, plus four interleavings.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Count triples, fours or fives on each side with binomial coefficients. |
| [Rust](../../../which-eight/reader/subsets.rs) | Find each valid eight-bit core, then increment every superset. |

**Shared inputs** · Within each axis the times are distinct. Each tile is an exact scalar value at an exact time.

**Match** · 163 queries · 7 expected rejections · two orders and two builds.

The ordered event stream has eleven x and four y labels. Three or more of each axis are required in the selected eight.

Flip byte 2 counting from zero in reply 1 counting from one. The comparator has to locate the altered reply.

**Boundary** · The Rust input holds axis names. Whether the measurement really is exact is decided elsewhere.

The program checks finite cases. Each theorem has its own inputs. See WhichEightExactLaw in the [statement inventory](../../../which-eight/common/WhichEight.terms).

[Earlier programs](../../results/program89.txt) · [Integer and Rocq](../../results/paired89.txt) · [Lean real geometry](../../results/real89.txt)

From which-clock run `python3 -B compare.py 89 --check`.

The digest covers the ordered compact JSON list of each request digest and expected response summary. Each release also records the digest over the actual reply summaries.

`7611adc814add622a6ddeade5de4b158569c1a63428bb732f797aaefb6acdc04`
