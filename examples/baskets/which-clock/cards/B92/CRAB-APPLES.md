# B92 · All four

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../all-four/MAP.md) · [Record](../../results/rows92.json)

## Which y change could I skip?

All 32,768 event subsets, with zero through eleven places on the clock.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Count x labels and locate a missing y. Recompute each of the four rival ellipses from its coefficients. |
| [Rust](../../../all-four/reader/stamps.rs) | Mark all supersets of seven-event cores and print a reason for every other case. |

**Shared inputs** · Identical event numbering. The Python geometry uses supplied rival coefficients.

**Match** · 18 queries · 6 expected rejections · two orders and two builds.

At each of those clocks, 1,981 masks win. Each rival changes exactly the y reading it replaces.

Flip byte 114688 counting from zero in reply 1 counting from one. The comparator has to locate the altered reply.

**Boundary** · The selection rule can change at twelve places. A missing label imposes no constraint.

The program checks finite cases. Each theorem has its own inputs. See AllFourClassifyLaw in the [statement inventory](../../../all-four/common/AllFour.terms).

[Earlier programs](../../results/program92.txt) · [Integer and Rocq](../../results/paired92.txt) · [Lean real geometry](../../results/real92.txt)

From which-clock run `python3 -B compare.py 92 --check`.

The digest covers the ordered compact JSON list of each request digest and expected response summary. Each release also records the digest over the actual reply summaries.

`5597fc6beb22c18e05c0a600592adc317441a41082b224f9e2beb51f63e4ee15`
