# The minimum cost of a missing change

[Erase one](index.html) · [Rules](README.md) · [Theorems](MAP.md)

| Change | Original position threshold | Fraction of sweep, twelve places |
|---|---:|---:|
| X1 | 844.05 | 0.010541865509 |
| X3 | 844.25 | 0.191732889530 |
| X5 | 844.45 | 0.372845833787 |
| X8 | 844.75 | 0.644368969685 |
| X11 | 845.05 | 0.915716732076 |
| Y1 | -86.55 | 0.156350375109 |
| Y2 | -86.45 | 0.377639585578 |
| Y3 | -86.35 | 0.598916371742 |
| Y4 | -86.25 | 0.820180683318 |

Through eleven clock places the [earlier classification](lean/AllFour.lean) shows why a missing y change can always defeat us.

At twelve or more, removing an x leaves four x and all four y. The earlier sufficient condition applies. Removing a y leaves five x and three y. The five x constraints force H(2000)<0 for the denominator H. Each of the four remaining y triples lets us prove alternating signs against one slanted line at 0, 1/2 and 1. The [image argument](lean/ConicClock.lean) gives a nonzero determinant and positive discriminant. Only a polynomial is evaluated at 2000. The sweep still ends at 1.

The [time windows](examples/clock.json) use integer endpoints at denominator 2·10¹³. Each contains the entire twelve-place time cell and the discrepancies possible at every finer precision. The [independent bounds](results/Agreement.txt) give the four signs after each y erasure by exact rational elimination.

## Four y events

With two y values left, a positive affine copy of the true x motion can pass at both exact times. A line now fits. In particular, losing Y1 and Y2 can defeat even the full fifteen.

A single-loss guarantee must work after removing either member of either pair {Y1,Y2} or {Y3,Y4}. If a pair originally lacked a member, one more loss could erase that pair entirely. Thus all four y changes were necessary before the erasure.

## Five x events

Suppose four available x thresholds cover all retained x events. Take their exact crossing times a<b<c<e, and erase Y4. We build a rival matching those four and the first three exact y times. The rival remains an increasing legal motion and cannot be a proper hyperbola.

Write f = X/D for the original translated x coordinate. Use the secant U(s,t) = (f(t)−f(s))/(t−s) and the second divided difference K(b,c,e) = (U(c,e)−U(b,c))/(e−b). Set

~~~text
R = 2,500,000,000
J = R K(b,c,e) / U(c,e)
H(t) = D(t) + (t−a)(−R + J(t−b)).
~~~

The original x secant is between 1.09 and 1.12. The second divided difference lies between 0.00129 and 0.0014. The proof gives 2,870,000 < J < 3,300,000. This makes H positive on [0,1] with strictly negative discriminant.

Take the quadratic numerator interpolating Hf at a,b,c. It also fits at e. To see this, the same numerator can be written

~~~text
X(t) + (t−a)(−R f(b) + (t−b)(J f(c) − R U(b,c))).
~~~

At the fourth point the discrepancy cancels by the choice of J. The y numerator interpolates H times the original y at the three y times. Separate secant estimates prove both coordinates increase throughout the interval. The negative denominator discriminant excludes a proper hyperbola even if the candidate degenerates.

The construction works for any sorted four real x times and three real y times on the sweep. Any four or fewer chosen x events can be padded with available x thresholds to make such a quartet. Together with the four-y requirement this proves the lower bound of nine.

The nine listed above attain it. Whether other nine-event selections work is a further question.
