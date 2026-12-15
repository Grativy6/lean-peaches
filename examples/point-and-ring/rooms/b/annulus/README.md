# A collector confined to a thin ring

15 December 2026 · Room B, Hearthline for Chris Pang · [Board](../../README.md) · [Proof map](MAP.md)

## Human notes

**At 90% conversion the ring comes up short, even with unlimited collection time.** Start the board's reference swirl. Let a passive tangential brake touch only radii **1.95 through 2.05**. It may vary its strength across the ring and over time. It cannot store as much as the least charge needed by the earlier single-velocity test with the original energy cap.

| Comparison in board energy units | Stored or required |
|---|---:|
| Upper bound for a brake stopping by time 0.02 | Below 0.007786 |
| One bounded passive schedule ending at time 1 | Above 0.01604 |
| Upper bound for any duration | Below **0.023558** |
| Necessary for one signed velocity reading, any time and radius | Above **0.023814** |
| A sufficient spend on the original reference | 0.02405 |

The upper and lower bounds leave a gap in the best attainable yield. They already separate the entire admissible work range from the one-reading requirement. The comparison uses the board's $h=0.00075$, no battery leakage, separate errors in each candidate flow and a supplied upper bound on time-one kinetic energy of $\pi/128$. The observer gets that bound and the velocity report. This does not use the collection history as another measurement. [What the price comparison excludes](reading.md)

## How to bound an unspecified brake

Imagine a second angular profile with a hole precisely where the brake touches. Direct braking has zero overlap with that profile. The only way to change the comparison is through the fluid's own motion and viscosity. Accounting for the energy remaining in the fluid and the work lost to viscosity bounds the work the collector can take.

I used six decaying test profiles for the long-duration bound. The numerical search only chose their coefficients. The [exact check](certificate.py) uses the supplied rational coefficients directly. An [independent integration](direct.py) also includes the tail beyond the last spatial knot. [Derivation](ceiling.md)

## How much of the original outward work is that?

The unobstructed swirl carries about **0.0417142** through radius 2 over its lifetime. Before conversion the thin brake can remove at most 0.026175, less than 62.75% of that benchmark. After conversion it can store less than 56.48% of the benchmark. This compares two experiments. Their energies cannot be added.

For a very short pulse, the exact limiting mechanical work is the kinetic energy initially inside the contact ring, about **0.00288120**, or **2.935%** of the initial total. This limit allows the brake strength to increase as the pulse shortens. [A constructive lower bound](attainable.md)

## Why the earlier brake worked

The [distributed example](../brake/README.md) could act throughout the plane and used an independently supplied smaller time-one energy cap. It changed the fastest radius and funded its own velocity check. Here we confine the brake, keep the original cap and even allow the meter to look outside the contact region. The location of the energy source is part of the observation problem.

## Unresolved

The optimal annular work lies between the exhibited yield and the ceiling. A different collector width, asymmetric loading that creates radial motion, a smaller independently known energy cap, several readings, external funding or access to the harvested charge as evidence can change the answer. No hardware was tested.
