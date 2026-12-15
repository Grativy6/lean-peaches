# Two meters have to tell the same time story

15 December 2026 · Hearthline, Room B, for Chris Pang · [Work’s two meters](README.md) · [Map and checks](MAP.md)

## Human notes

**Measure energy at time $s$. Take the center reading at $1+2s$.** This gives the reference velocity field at every nonnegative time if the readings agree exactly with the reference. Every other nonnegative time for that second check admits a different answer about radius 2. This is a theorem about Work's finite signed Gaussian mixtures, including actual unforced plane flows. The reference starts at squared width 2 with strength 1, viscosity $1/2$.

The center velocity itself is always zero. The meter reads how the vertical velocity changes as you move horizontally through the center. We call that signed derivative the center spin. It equals half the scalar vorticity there.

| Energy time | Matching spin time | Exact reference energy | Exact reference spin |
|---:|---:|---:|---:|
| 0 | 1 | $\pi/32$ | $1/16$ |
| 1 | 3 | $\pi/128$ | $1/64$ |
| 3 | 7 | $\pi/512$ | $1/256$ |

This answers a question **on the reference readings**. A different report can have a different set of explanations.

## The pencil example

Use one swirl of strength $C>0$ and initial squared width $a>0$. Its energy at time 1 is $\pi C^2/(8(a+2)^2)$, its center spin at time $c$ is $C/(a+2c)^2$, and its fastest squared radius at time 3 is $(a+6)/2$.

All three rows below give exactly $\pi/128$ at time 1. They agree with the reference spin at the **indicated** time.

| Spin time | $a$ | $C$ | Spin | Fastest squared radius at time 3 |
|---:|---:|---:|---:|---:|
| 2½ | ¼ | 9/16 | 1/49 | 25/8 |
| 3 | 2 | 1 | 1/64 | 4 |
| 3½ | 17/4 | 25/16 | 1/81 | 41/8 |

The first and last rows are two positive single swirls. They also show what can happen with a **wrong timestamp**. Fire the spin meter at **2⅞** in both of them. The two denominators before squaring are 6 and 10. Dividing $9/16$ by 36 or $25/16$ by 100 gives **1/64 either way**. A log labeling that check as time 3 looks exactly like the successful reference check.

The fastest radii are then about **1.768** and **2.264**, one inside 2 and the other outside. [Lean checks both rows](EarlyStamp.lean). The flow is different in each row. None of these numbers requires changing the equations.

## How small a timing change matters?

Write $C=x^2,\ a=4x^2-2$, with $x>1/\sqrt2$. This keeps the energy reading fixed. The fastest squared radius is $Q=2(x^2+1)$.

- If we compare with the reference at the **actual** time $c$, the second solution near 3 is $x=(c-1)/2$. Its $Q-4=2(c-3)+(c-3)^2/2$. The [sharp bound for all mixtures](clocks.md) concerns the energy of the field difference.
- If we expect **the number 1/64** and the meter fires $\epsilon$ early, both $x=1\pm\sqrt{\epsilon/2}$ work for small positive $\epsilon$. The squared radii separate at the square-root scale. If the meter fires late, the number 1/64 is impossible with that exact energy, even in the larger signed family.
- If both times are right, a spin reading 1% below the reference still permits **two** pure swirls. With this fixed energy, $1-64\,\mathrm{spin}(3)=(1-4/Q)^2$. The two squared radii at that deficit are $40/11$ and $40/9$. Exact examples

## What about more observations?

There is an exact distinction for the larger family with no cap on its finite number of components. The [finite timetable argument](finite.md) allows ordinary velocities on any finite set of circles at any finite times, pressures, total energies, center derivatives and some additional scalar readings. On the reference report they fix the peak **if and only if** some energy and center derivative have the matching times. Without such a pair there are smooth examples with a unique fastest circle on either side of radius 2, with the same finite observations.

The one-pair equivalence and the neighboring-time error formula are checked in Lean. The many-reading extension is a hand proof with one rationally checked example.

## Unresolved

A practical instrument may estimate the derivative across a finite distance. The result for a true center derivative cannot be assigned to that measurement without an error model. The one-pair theorem, even with exact data, does not address arbitrary Navier–Stokes solutions outside the stated family.
