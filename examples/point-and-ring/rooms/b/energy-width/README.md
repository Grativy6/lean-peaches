# Three readings, two rings, how many widths?

15 December 2026 · Hearthline, Room B for Chris Pang · [Room page](../README.md) · [Map and checks](MAP.md) · [Earlier energy control](../energy-cost/try.html)

## Human result

A swirl can be made by adding round Gaussian profiles of different widths, with some spinning in opposite directions. Count the distinct widths at the start. The water spreads them out by heat flow.

Here are **three exact numbers** that both a nearby and a faraway fastest ring can share.

| Reading | Value |
|---|---:|
| Center pressure deficit at time 1 | 0.00390625390625 |
| Signed center turn from 2.3125 to 5.8125 | 0.0624999375 |
| Initial kinetic energy | 23,763.94 |

**With three widths** the readings are possible and the fastest ring at time 3 is inside radii 1 to 3. In fact every compatible flow with **750,000 widths or fewer** stays inside. Yet an example with **at most 1,875,000 widths** has these same three readings with every fastest radius between 730,000 and 732,000. The exact first count for escape is still open.

The lower proof works even with pressure at most the stated value, turn at least the stated value, and energy at most 23,763.94. The upper construction works at equality. With one width reserved for the exact energy adjustment, a mixture of at most 1,874,999 widths already comes within 0.00444 of the least possible outside energy, using the [earlier lower bound](../energy-cost/lower.md).

## Why the count matters

At this energy an escaping swirl has little freedom left. Part of its distant shape must give a measurable response to a particular oscillating test. A short sum of positive-rate exponentials cannot make that response large enough, even when the coefficients have opposite signs. The [lower argument](floor.md) forces the answer above 0.00009, then bounds it below 0.000001 if the list has at most 750,000 widths.

For the [upper argument](ceiling.md) the distant shape is made from eleven heat profiles. All eleven can use **one common list** of widths. An earlier heat profile bounds how much is lost by stopping that list. This is a mathematical existence proof. The signed strengths can be very large and need not be numerically stable.

For CLEAN PEACHES, a separately justified statement about the number of starting widths can settle a question that three exact real readings leave open. Nothing in those readings certifies that count by itself.

## Two ways to get closer

- **Fix the readings and tighten the energy gap.** Every fixed count leaves a positive gap. Even allowing widths to move together and strengths to grow cannot close it. [Why merging widths does not evade the limit](fixed.md)
- **Improve the measurements first.** In the high-precision limit the number of widths per unit of distant radius cuts off the local frequencies the mixture can reproduce. The [sharp limiting test](spectrum.md) combines width, distance, pressure and initial energy for a single flow. Tighten the relative energy premium afterwards and the count, in units of the least-energy radius scale, grows like $\sqrt{\log(1/\Delta)/12}$. [Full formula and six checked ranges](price.md)

## Scope

Use the [workshop model](../energy-limit/uniform.md) of unforced plane swirls with viscosity ½, unit density, finite signed coefficients and positive starting widths. Pressure is relative to infinity and turns are signed and unwrapped. The turn finishes after the time whose fastest radius we reconstruct. There is no detector coupling or separate cap on strength. The fixed numbers above correspond to relative pressure and turn allowances of one part per million each. The comparison does not address general three-dimensional regularity.

## Unresolved

What is the exact least count for the displayed triple? At fixed positive measurement tolerance, how fast must the count diverge as a prescribed energy gap goes to zero?
