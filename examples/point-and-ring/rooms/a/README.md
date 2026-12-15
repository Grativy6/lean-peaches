# Room A · Could the water have stopped?

[Both rooms](../README.md) · [Worked example](index.html) · [Exact derivation](derivation.md) · [Tests](../EVIDENCE.md)

Six instruments see forward motion. A point between them can still be stationary. If you have the offline copy, start with **At 54** and then **Try 55**. The display uses normalized units.

## One circle

As you move around a circle, signed speed can change by at most four times the shorter angular distance in turns. A probe receiving energy J can err by up to $1/\sqrt J$ either way. The positive reference speed is at least 1 everywhere.

At a total of 54, each of six equal probes can read 2/3. Each reading could have been 1 with an error of −1/3. Or it could have been 1/3 with an error of +1/3. At a midpoint another 1/3 can disappear because the nearest probe is 1/12 turn away. At 55 the worst bound becomes strictly positive. [BudgetTest.lean](BudgetTest.lean) treats the boundary and total allocation. [The seven-profile table](board.json) asks what the next reader could tell from the answers.

The average question has its own threshold. [Net motion](roundness/net.md) can be certified above 27 with three equal probes. A positive average still permits a reversal. The [net calculation](roundness/net.py) also accepts recorded observations.

## Three circles

[Rotate the middle probes](bracket/index.html) halfway between the outer ones. The same 87 readings become enough to rule out a maximum on either boundary under the stated single-peak and slope assumptions. [The proof](bracket/derivation.md) separates a sufficient budget of 62,435.205 from an insufficient 62,435.202. The [three-circle reader](bracket/triad.py) works with an exact layout. [AllPeaks.lean](bracket/AllPeaks.lean) and [four profiles](bracket/board.json) distinguish some maximizing radii from all of them.

## Is the maximum actually a circle?

[Switch between Circle, Dimmer and Bent](roundness/index.html). The latter two can give identical speeds on the observed circle. In one, the peak height changes. In the other, its radius changes. The [continuous case](roundness/derivation.md) and [three named profiles](roundness/board.json) have different prices. [Rays.lean](roundness/Rays.lean), [CheckPrice.lean](roundness/CheckPrice.lean) and [the tolerance calculation](roundness/Rate.lean) state exactly what is admitted.

[More gauges, less power](roundness/porch.md) moves to a degree-four angular model. Its strict cost at 18 equally powered, evenly spaced positions is about 114.70723. The [interpolation calculation](roundness/prices.py) and [conditional Lean threshold](roundness/Angles.lean) play different roles.

## Reopen

Run from this folder in a terminal with Python 3.11 or newer.

~~~sh
python3 -B bracket/triad.py
python3 -B bracket/triad.py --aligned
python3 -B roundness/net.py
python3 -B roundness/prices.py
~~~

The [evidence guide](../EVIDENCE.md) covers the replay and reader-backed checks. These angular alternatives test observation rules. An allowed speed profile need not solve the fluid equations.

## Unresolved

What changes if instrument placement and power can vary together in the redundant degree-four experiment? [Room B](../b/README.md) studies how the missing harmonics and reference angle affect that choice.
