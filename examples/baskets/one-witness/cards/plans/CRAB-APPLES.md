# B85 companion · Seven switches

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../MAP.md) · [Record](../../results/plans.json)

## Did the first ellipse already match every decimal reading in motion?

Three trajectories. Examine all 16,384 plans on fourteen exceptional labels.

| Reader | Method |
|---|---|
| [Python](../../voices.py) | Solve quadratic rows, locate adjacent swaps and translate each pair into a restriction. |
| [Rust](../../../one-witness/voices.rs) | Find the differing events, retain the chosen labels and compare their order directly. |

**Shared inputs** · Same equations and lattice labels. Both ignore the clock cost of choosing a speed.

**Match** · 55 queries · 6 expected rejections · two orders and two builds.

2,187 plans work. Nine retain every display. Four retain all displays while omitting only seven lines.

Flip byte 8192 counting from zero in reply 49 counting from one. The comparator has to locate the altered reply.

**Boundary** · Continuous existence and impossibility are proved separately. The two event readers share the endpoints.

The program checks finite cases. Each theorem has its own inputs. See trip_iff in the [statement inventory](../../../one-witness/inventory.json).

[Full comparison](../../MAP.md) · [Handoff](../../ENGINEERING.md)

From one-witness run `python3 -B voices.py plans --check`.

The digest covers compact, ordered JSON pairs of requests and expected replies. See the reader for field order, lengths and payload digests.

`62078475f1a3eba0fcd76bb90edfa072c9957b0909dabe8eb1630a7dd4147813`
