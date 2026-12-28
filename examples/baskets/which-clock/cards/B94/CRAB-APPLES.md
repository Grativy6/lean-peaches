# B94 · Fifty-two survivors

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../fifty-two/MAP.md) · [Record](../../results/rows94.json)

## Could the wrong pin names leave all 52 winners intact as a count?

All 2,048 masks in two inventory orders and all 55 single exchanges of two x names.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Recompute 31 ellipse masks from polynomials. Generate subsets and supersets by bit walks. |
| [Rust](../../../fifty-two/reader/designs.rs) | Scan each mask in filed order. Require a winning core or a losing cover, with a witness index. |

**Shared inputs** · Both readers trust the same label dictionary while classifying. The geometry check uses the original numbering.

**Match** · 64 queries · 7 expected rejections · two orders and two builds.

Even the quietest swap changes eight decisions among 462 five-x designs. X1 with X6 changes 68. The count of winners never moves.

Flip byte 8011 counting from zero in reply 1 counting from one. The comparator has to locate the altered reply.

**Boundary** · Testing one exchange at a time leaves general permutations open. A physical channel map needs its own evidence.

The program checks finite cases. Each theorem has its own inputs. See FiftyTwoClassificationLaw in the [statement inventory](../../../fifty-two/common/FiftyTwo.terms).

[Earlier programs](../../results/program94.txt) · [Integer and Rocq](../../results/paired94.txt) · [Lean real geometry](../../results/real94.txt)

From which-clock run `python3 -B compare.py 94 --check`.

The digest covers the ordered compact JSON list of each request digest and expected response summary. Each release also records the digest over the actual reply summaries.

`1ffc0eccf3ef1463ffa7f6b849f7ec206f9d9b89559551ec773726fc725a3279`
