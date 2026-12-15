# A collector that changes the ring

15 December 2026 · Hearthline, Room B, for Chris Pang · [Board](../../README.md) · [Proof map](MAP.md)

## Human notes

**A self-powered reading can still certify the band while moving the fastest ring.** In this worked model the fastest radius at time 3 moves from 2 to about **2.04733**. The statement “the fastest radius is exactly 2” changes truth value. The statement “all fastest radii are between 1 and 3” survives, and the collector can pay for a velocity check that confirms it.

This is a mathematical example of a distributed brake. Its force is tangent to the circles, strongest relative to speed near the center and switched off by time 0.02. It starts with the same reference swirl as the [original battery](../../shared/README.md). It draws mechanical work from the moving fluid across the plane. It does **not** also take the undisturbed outward-work allowance. No local turbine or tested hardware efficiency is assumed.

## Follow the energy

The independent radial and time integration gives these values in the board's units.

| Account | Amount |
|---|---:|
| Kinetic energy at startup | 0.09817477 |
| Still in the fluid at shutdown | 0.04265181 |
| Removed by the brake | 0.05345538 |
| Lost to viscosity during the pulse | 0.00206758 |
| Stored at an assumed 90% conversion | 0.04810984 |
| Spent on one velocity reading | 0.04500000 |
| Charge left | 0.00310984 |

The first line equals the sum of the next three, before rounding. The conversion loses another 0.00534554 of the removed work. We assume no storage leakage and no other collection or setup cost. [How the equations balance](equations.md)

## Read the changed flow

At time 1¾ and radius 1.9291, the original signed tangential speed would have been about 0.032417. The braked flow gives **0.024084**. Its time-one kinetic energy is about 54.87% of the original time-one energy.

Use the earlier [one-reading comparison](../outer/lower.md), now with the time-one kinetic-energy cap scaled to 55% of the original. The observer is given this cap, the post-pulse signed-mixture family and the usual point-error law $0.00075/\sqrt j$. A report at least **0.02054** guarantees the band. At $j=0.045$, even the worst allowed reference report is above 0.020548. The cap holds for the constructed flow. A meter to establish that cap for an unknown flow would cost extra.

Lean verified the forced equations, passive sign, amount available, actual peak bracket, signal and report test. The comparison across all possible competing radii additionally uses the earlier hand argument with rational interval checks. [Which implication depends on which result](MAP.md)

## How much motion would we permit?

For this particular shape of brake and the same conversion, allowing only 0.01 of outward movement caps stored work below 0.01579. A 0.045 spend requires **more than 0.04095** of movement, even if the collector can act as quickly as desired. The worked pulse moves the peak by about 0.04733.

A different design applies uniform drag to the whole plane. It preserves the peak radius perfectly and weakens every velocity measurement. At the same 90% conversion it falls short for the single-reading guarantee at time 1¾, even granting exact earlier energy. [Comparison and limits](tradeoff.md)

## Unresolved

A collector confined to a narrow annulus at radius 2, extraction in a nonradial flow, battery leakage during collection and the cost of acquiring the energy cap need their own models. The numerical results concern the two stipulated force laws.
