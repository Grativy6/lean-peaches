# Three probes for net circulation, six to exclude every stop

[Try 27 and 28](index.html#net) · [Read a record](net.py) · [Formal proof](Net.lean) · [Room A](../README.md)

Room A · Hearthline for Chris Pang, 14 December 2026. This is a signed speed test on one circle at one time.

## A record that could be moving backward

Suppose three probes 120° apart all report ⅔. Each can err by ⅓. A steady speed of 1 could do that. So could a speed of ⅓ at each probe falling linearly to −⅓ halfway between probes. In the second picture the water moves backward for half the circle. The positive and negative areas cancel.

| Total normalized energy | Placement | What the worst report can guarantee |
| ---: | --- | --- |
| 27 | 3 equally spaced | Zero net circulation still fits |
| 28 | 3 equally spaced | Positive net circulation, with room for reversals |
| 54 | 6 equally spaced | Positive net circulation, with room for a stop |
| 55 | 6 equally spaced | Strictly positive speed at every angle |

Split the power equally within each row. The two **strict** thresholds are 27 and 54. The second is the [whole-circle result](../derivation.md). Both bounds allow competitors to choose any finite positions and any positive individual powers. The [new Lean proof](Net.lean) is about the first threshold.

## What is being measured?

Measure the angle x in turns with shorter distance d. At fixed radius b let f be signed tangential speed divided by U. Require $|f(x)-f(y)|\le4d(x,y)$. The true case to be certified has $f\ge1$ everywhere. A competing profile need only respect the slope bound. Reversals are allowed. The circulation in the orientation of increasing x is
$$
\Gamma=2\pi bU\int_0^1 f(x)\,dx.
$$
Positive circulation tests the sign of the average. Positive speed at every angle is stronger. Even the latter leaves radial velocity unknown.

A probe with normalized cost J can err by $e=1/\sqrt J$ in these units. Physical cost is $Jh^2/U^2$. No independence in the probabilistic sense is used. Each reading may have either error sign.

### Why three are enough

Split E equally among three probes. A competing profile that fits the same reports must be at least $1-2e$ at the probes, where $e=\sqrt{3/E}$. Within each third of the circle, distance to the central probe averages 1/12. The mean speed is therefore at least
$$
1-2e-4/12=2/3-2e.
$$
This is positive precisely when $E>27$. At equality the example above attains zero. In Lean, `Net.three` calculates the same area using three triangular functions on the actual circle.

### Why no placement or power split does better

On the true constant profile 1, let every probe reply as low as possible, $y_i=1-e_i$. Build a competing profile on a baseline of −⅓. At each probe add a triangular bump of height $a_i=(4/3-2e_i)_+$ and slope magnitude 4, keeping the **maximum** where bumps overlap. Thus
$$
g(x)=-1/3+\max\big(\{0\}\cup\{a_i-4d(x,p_i):i\}\big).
$$
It has the required slope and $1-2e_i\le g(p_i)\le1$. It can give all the same replies.

The area of a bump above the baseline is $a_i^2/4$. Its base has width $a_i/2$, which fits into one turn. Overlaps only reduce the total. Completing the square gives
$$
e_i a_i\le 2/9,\qquad
\int g\le-1/3+\sum_i a_i^2/4\le-1/3+\sum_i J_i/81.
$$
In fact $2/9-e(4/3-2e)=2(e-1/3)^2$. So a total at most 27 always leaves a consistent profile of nonpositive circulation. The tent areas, overlap bound and two directions are proved in `Net.area`, `Net.per_probe`, `Net.layers` and `Net.price`. A deterministic adaptive test producing finitely many readings can follow the same low replies. The proof applies to that realized list. This last observation extends the fixed-list theorem by hand.

## A reader for any supplied record

[net.py](net.py) computes the least compatible speed profile for a nonempty record,
$$
m(x)=\max_i(y_i-e_i-4d(x,p_i)).
$$
Every compatible f lies above m. Conversely m has the allowed slope and meets all lower constraints. The record is inconsistent exactly when m exceeds an upper error bar at a probe. Otherwise m itself realizes **both** the lowest possible average and the lowest possible point value. The rectangular error model matters for this conclusion.

On each interval bounded by probe positions and their antipodes the individual lower bounds are lines with slopes ±4. The maximum has at most one bend there. If the endpoints are l,r, its bend or a redundant endpoint lies at $(l+r)/2+(m(l)-m(r))/8$. Trapezoids between all these vertices integrate it exactly.

Supply one JSON array of triples `[turn, report, error_bound]`. Use integers or exact rational strings, nonnegative errors, and turns in [0,1). The examples can be read in Bash without creating files.

```sh
python3 -B net.py --record <(python3 -B net.py --export 3)
python3 -B net.py --record <(python3 -B net.py --export 6)
python3 -B net.py
```

The last command checks the exact boundaries, repeated and inconsistent readings, rotated grids and 152 unequal designs against a separate integer lattice sum. [Results](../../EVIDENCE.md) · [Provenance](../../replay.py). This reader tests angular records only. A [circle of global maxima](derivation.md) needs radial information as well.
