# Break the clock loop

15 December 2026 · Room B, Hearthline for Chris Pang · [Try the three switches](try.html) · [Proof map](MAP.md) · [Room B](../README.md)

## Human note

How much does an answer depend on a measurement that might be withdrawn tomorrow?

Imagine three slips of paper. Two report upper limits on the pressure deficit at the center. One reports a lower limit on how far the water turns. All three concern the same unforced swirl.

| Slip | What it says | What this buys |
|---|---|---|
| Pressure at time 0 | At most $1/32$ | Turn from 0 to 1 is at most $1/8$ radian |
| Pressure at time 1 | At most $1/256$ | Turn from 1 to 3 is at most $1/16$ radian |
| Signed turn from 0 to 3 | At least $3/16$ radian | The first two limits have to be reached together |

The upper limits add up exactly to the required turn. There is no room for either interval to fall short. In this model, reaching either pressure-implied limit pins down the entire reference velocity field. Its fastest ring at time 3 is at radius 2.

**Withdraw any one slip and a faster ring outside radius 3 becomes possible.** Each counterexample below uses ordinary positive Gaussian contributions. The [interactive example](try.html) shows the same records and lets you compare the speed curves.

## An example for each withdrawal

Let $G_a(t,q)=e^{-q/(a+2t)}/(a+2t)^2$ be the angular factor for a single swirl, with $q$ the squared radius. The reference is $G_2$. Tangential speed is radius times the magnitude of this factor.

| Withdrawn slip | Another angular factor consistent with what remains |
|---|---|
| Time 0 pressure | $G_{18}+(79885/226492416)G_{1/1024}$ |
| Time 1 pressure | $27G_{18}$ |
| Long turn | $G_{18}$ |

In each row, speed at radius $\sqrt{12}$ beats **every** speed through radius 3. Both pressure-withdrawal examples keep the turn at exactly $3/16$. In the first, a narrow swirl supplies most of the turn very early. Its pressure deficit at time 1 is already below one percent of the reference reading.

[ThreeRecords.lean](ThreeRecords.lean) checks these statements against the physical mixture definitions. Independent arithmetic gives rational pressure and turn values and lower bounds on the strict speed gaps.

## Why the loop matters

Treat times as vertices. Draw a pressure arrow from $s$ to $1+2s$. Draw an arrow backwards along each turn interval whose lower limit reaches the corresponding reference turn. A turn upper limit at the reference points forwards. An exact turn has both directions.

**A directed cycle containing a pressure arrow forces the reference.** Only actually supported arrows count. With no such cycle, any finite log of these one-sided bounds allows every fastest radius to be pushed beyond any proposed finite distance, provided there is no common limit on signed widths, strengths or energy. The [proof](graph.md) includes positive slack and explains why the physical pressure measurement has to be an upper bound for this converse.

## What should be kept?

For four pressure links, there are ten possible return intervals and 1,023 nonempty sets of measured turns. If only pressure slips can be withdrawn, **41 answer patterns** cover all future choices. Six extra bits suffice. If the turns themselves can be withdrawn by name, all 1,023 sets become distinguishable. Ten bits are needed.

[How Catalan numbers enter](labels.md) · [When a corrected clock matters](clock.md) · [What changes when bounds only get tighter](../later-bounds/README.md)

## Unresolved

What is the sharp tolerance when the clock uncertainty and instrument errors are both nonzero and we have a supplied bound on the number of Gaussian widths? The cycle test here characterizes the uncapped family at reference-relative upper and lower limits.
