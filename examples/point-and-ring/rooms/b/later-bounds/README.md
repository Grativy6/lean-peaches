# What comes back after 137?

15 December 2026 · Hearthline, Room B for Chris Pang · [Try the local worksheet](try.html) · [Proof map](MAP.md)

## Human note

Both senders told us **137**. One got it from $19+2(59)$, the other from $17+2(60)$. How much else should they send if somebody may bring us a better measurement tomorrow?

Keep the unforced plane experiment with a supplied cap of 319 Gaussian widths. The [OneTotal rule](../one-total/README.md) accepts totals through 136 here. Each new measurement is an independently supported bound on the *same* flow at the *same* time. Keep the smaller of the earlier and later limits.

| Evidence added to the original report | Pressure 19, turn 59 | Pressure 17, turn 60 |
|---|---|---|
| None | 137 · Open | 137 · Open |
| Pressure excess at most 18 ppm | 136 · Inside | 137 · Open |
| Turn shortfall at most 59 ppm | 137 · Open | 135 · Inside |

The direction flips. An earlier pressure limit of 17 already beats 18, and an earlier turn limit of 59 already meets 59.

**A sharper proof also covers all 69 splits of 137 through cap 321 without either update.** The seven bits below are needed to preserve the exact answers of a named decision rule. The band itself needs no split at 319 under the new proof. [What the water does](physical.md)

## What a sender must keep

Suppose cap and total are already visible and the sender must preserve every later OneTotal answer. Either instrument or both may be checked again. The new limits may be chosen after the original report is sent.

| Width cap | Largest passing total | Different patterns of later answers at 137 | Minimum extra bits |
|---|---:|---:|---:|
| 318 | 137 | 1 | 0 |
| 319 | 136 | 69 | 7 |
| 1,504 | 30 | 32 | 5 |
| No cap supplied | 0 | 2 | 1 |

At 1,504, the original turn limits from 16 through 53 all leave both original coordinates too expensive. Either new measurement on its own still leaves the other over budget. The same pair of new measurements can help every one of them together. Those 38 splits share a label. The other 31 each need their own.

If the receiver may choose **both the cap and the tighter bounds later**, all 69 splits must be distinguishable. In fact for any original whole-ppm total $b$ from 0 through 400 the exact number of labels for that task is $\lfloor b/2\rfloor+1$. The sender can retain the turn allowance alone since pressure follows by subtraction.

The costs are additional fixed-length labels. The question, cap policy, total, units, clock and validity of the readings still have to be shared. If only a cap changes, [the earlier total alone](../one-total/README.md) gives every OneTotal answer. If one fixed follow-up is specified **before** transmission, its answer costs at most one bit.

## One bit that really changes what follows

With no width cap, the total 137 forces a positive pressure allowance. A new zero pressure allowance makes the old turn split matter. Was that original turn allowance zero? If yes, the combined record forces the reference. If no, some permitted mixture still has a distant faster ring. One bit suffices for all later tightening questions in this case, and the opposing flows prove that one is necessary even if the proof method changes. [Construction](physical.md)

[Minimal labels for any sequence](labels.md) · [69-state CLEAN PEACHES example](follow137.json) · [Rust check](../../EVIDENCE.md) · [Lean replay](../../replay.py)

## Unresolved

The old bounds have to remain valid. Revoking an old calibration or changing the clock would require a different calculation. The least information needed to decide the physical band for every finite cap remains open.
