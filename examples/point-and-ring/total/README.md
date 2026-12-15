# The bit that a better estimate saved

[Try both proofs](index.html) · [First rule](AllowanceReader.lean) · [Room B’s proof](OneTotal.lean) · [Replay](replay.py) · [Fluid model](../README.md)

Two reports say 137. One sender calculated 19 + 2×59, the other 17 + 2×60. A component cap changes from 317 to 318. Do both senders still have a guarantee about where the water moves fastest?

| Cap | First test, out of 69 possible splits | Stronger test, same splits |
|---:|---:|---:|
| 317 | 69 | 69 |
| 318 | 60 | 69 |
| 319 | 0 | 0 |

To reproduce the [original verdict](../../receipts/SEVENTEEN.md) at 318 we need one more bit. Did the second number reach 60? For the stronger guarantee the total suffices. Reconstructing the pair takes seven bits using a fixed-width label. The tests leave the last row open.

## Exact claim

Take the [finite signed Gaussian mixtures](TwoBills.lean) in the plane with positive initial squared widths, viscosity 1/2, and density one. The [cap](PressureBand.lean) N bounds the number of terms in an available representation. Supply nonnegative whole allowances p and d in parts per million.

- At time 1 the [central pressure deficit](PressureNorm.lean), relative to infinity, is at most $(1+p/10^6)/256$.
- The [signed center turn](Accumulation.lean) from time 1 to time 3 is at least $(1-d/10^6)/16$ radians.

Put $b=p+2d$. Both tests require $b\le400$. The first compares $21747000(N+1)b$ with $(995499-150b-d)^2$. Room B’s sufficient condition is

$$21747000(N+1)b\le(995499-150b)^2.$$

When it holds, the speed at time 3 attains a maximum and every maximizing radius is strictly between 1 and 3. The [formal definition](BandMargin.lean) uses squared radius, so its bounds are 1 and 9. Without a cap the rule accepts only zero total. These are sufficient tests for this mixture family. A failed test leaves the location unsettled.

## Where the saving comes from

In the [moment expansion](AllowanceSeries.lean) the squared residual moments cost at most $b/10^6$ and the initial moment is at most $d/10^6$. For the five remaining coefficients in the finite truncation, $rx\le149.5x^2+r^2/598$ follows from a square. The earlier weight was 150. The saving of half a unit per unit of total covers the full allowance $d\le b/2$. The larger constant still fits, using $\exp(1/2)<1.649$ for the tail. [OneTotal.lean](OneTotal.lean) proves the resulting center estimate and carries it through the near and far comparisons.

The [new predicate](OneTotal.lean) evaluates the old arithmetic at $(b,0)$. The actual turn measurement remains unchanged. The independent estimate is why that arithmetic works for all splits.

| Result | What it buys |
|---|---|
| `RingLab.Allowance.guarantees` | Soundness of the original sufficient test |
| `RingLab.OneTotal.sound_total` | Soundness from the total with the same physical hypotheses |
| `RingLab.OneTotal.preserves` | Every old success still passes |
| `RingLab.OneTotal.union_of_splits` | The new rule accepts exactly the totals for which some split passed the old test |
| `RingLab.OneTotal.every_cut` | All 17 exceptional cases in the original arithmetic pass the new rule |

## A separate replay for this chapter

From [the fluid folder](../MAP.md) with its Lean 4.33.1 toolchain and pinned Mathlib packages installed, run

~~~sh
python3 -B total/check.py
python3 -B total/replay.py
~~~

The arithmetic check uses Python alone. It compares first-rejection caps for all 40,401 splits through 400, verifies the browser table and counts 940 additional passing triples. The proof replay compiles the 40 sources here, three fluid modules from the parent folder and two shared receipt modules. It uses temporary objects, runs Leanchecker and also runs a matching Lean4Lean in small groups if its executable is supplied in `LEAN4LEAN`. The original single-swirl replay remains available separately.

This chapter comes from the Hearthline workshop for Chris Pang, 15 December 2026. Room B supplied the pressure and width argument and the stronger total estimate. Hearthline_Work supplied the allowance tests, translation and comparison.
