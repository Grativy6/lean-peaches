# When time carries the missing digits

[Try the lab](index.html) · [Proof map](MAP.md) · [Replay](README.md)

## Observation rule

The time t is the exact fraction of maximum clearance. Coordinates use the original grid units. The parent motion is X(t)/D(t), Y(t)/D(t). Its coefficients, in increasing powers of t, are

| Polynomial | Constant | Linear | Quadratic |
| --- | ---: | ---: | ---: |
| X | 1117906717836720 | 938082390840 | 220085019 |
| Y | −114726784278288 | 652213807728 | −119305347 |
| D | 1324473818080 | −620267928 | −988036 |

These are the expanded pivot-arm formulas used in earlier studies. The formal files check positivity of D, strict increase in both coordinates on the unit interval and the parent hyperbola equation.

At n places let k = 10ⁿ. The integer label j is allowed for coordinate x when 2j−1 ≤ 2kx ≤ 2j+1. A competing motion is consistent if, at every time and for each coordinate, there is a common label. It uses polynomials P,Q,H of degree at most two and the pair P/H, Q/H with H strictly positive on the interval.

## Why the crossing time is earned

Suppose the true x crosses the boundary (2j+1)/(2k) at an interior time t₀. Before t₀, every allowed reading is at most j. Any competitor sharing a reading then has 2kP−(2j+1)H ≤ 0. After t₀ the inequality reverses.

This polynomial is continuous. It has to vanish exactly at t₀. For example, if its value there were positive, it would already attain half that value somewhere earlier. This contradicts the earlier inequality. A negative value gives the other contradiction. No particular decision at the tie was used.

## Five x readings and three y readings

At tenths the parent crosses eleven x boundaries and four y boundaries. Select these eight exact scalar events.

- x equals 844.15, 844.25, 844.35, 844.45 and 844.55.
- y equals −86.55, −86.45 and −86.35.

At n ≥ 1 use boundaries 844.1 + (2j+1)/(2k) for j from 0 through 4 and −86.6 + (2j+1)/(2k) for j from 0 through 2. Every one is strictly between the corresponding endpoint values. In each coordinate the chosen times are distinct.

The polynomial P D − X H has degree at most four. Agreement at the five x times gives it five distinct roots. Both systems check the successive divisions by linear factors and conclude all coefficients vanish. Solving the resulting five linear equations for the six coefficients of P and H gives

~~~text
D(0) P = H(0) X
D(0) H = H(0) D.
~~~

This step uses the displayed parent coefficients. It handles the possibility of a common factor in a proposed fraction by checking the actual coefficient rank. At the three y times, D(0) Q − H(0) Y vanishes. It has degree at most two. Thus it vanishes identically. All three polynomials agree up to the same positive factor.

Five x and three y are an explicit sufficient set. The proof of the decimal threshold does not claim that every eight-event subset is sufficient.

## A rival at zero places

The parent changes its integer x print at x = 844.5, time a, and its y print at y = −86.5, time b. Both are unique and 0 < b < 1/3 < a < 1. Define

~~~text
x₁(t) = 844.5 + (t − a)/(4(1+t²))
y₁(t) = −86.5 + (t − b)/(4(1+t²)).
~~~

The rival uses one positive quadratic denominator. Both coordinates increase strictly. Neither encounters a second integer threshold, and the side of the relevant threshold is determined by t−a or t−b respectively. Every allowed integer label agrees in both directions, even at a tie. Yet the initial horizontal positions differ.

With u = x₁−844.5 and v = y₁+86.5, the equation is

~~~text
4(bu−av)² + 4(u−v)² − (b−a)(u−v) = 0.
~~~

Its discriminant is −64(a−b)² and four times its homogeneous determinant is −4(a−b)⁴. It is a proper ellipse with real points. This supplies the sharp counterexample.

## What the measurement buys

The exact conclusion concerns an uninterrupted synchronized record within this model. Precision of the coordinates is only one resource. Exact transition times are real-valued data. Rounding those times or hiding the clock law would require another theorem.
