# How accurate must the clock be?

[Experiment](index.html) · [Replay](README.md) · [Proof map](MAP.md)

## Allow independent timing errors

Write r for the fraction of maximum clearance. The nominal values are i/10000 for ticks 58, 1724, 5234, 8281, 9942. Set T = 10¹⁵ and t = Tr. Each observation may move by any h with −d ≤ h ≤ d in these new t units, subject to staying on the arc. One unit in the spatial coordinates is 0.001 of a simulated disk radius.

The reader only sees each ten-place coordinate pair. Just as before, every true point anywhere in each closed rounding square is allowed. The proof permits either nearest report when the actual signal is exactly on a boundary. It is a worst-case model. No probability law on errors is assumed.

## The exact threshold

~~~text
A = 225856570179758560000000000000000000000
B = 11967159282897872341179393600000000000
C = 4088914826036653396
F(d) = A − Bd − Cd²
~~~

The guarantee holds **if and only if F(d) > 0**. For d ≥ 0 this is equivalent to

~~~text
d < 2A / (B + √(B² + 4AC)).
~~~

Multiplying the proposed strict inequality by the positive conjugate factor gives

~~~text
(2A − (s+B)d)(2A + (s−B)d) = 4A F(d),     s² = B² + 4AC, s ≥ B.
~~~

The two systems prove the factor test and the strict integer bracket. Rocq additionally instantiates the standard real square root. The nominal schedule works at d = 0. The valid budgets have a supremum and no largest element.

## Where the quadratic comes from

Use w = 1 − (497/1396)r, X = 641−w, Y = 148+w, Z = 396−w, H = 438+w. The same moving joint is the intersection of two pivot lines. With L = 308X−379Y, J = 874H+1078Z the homogeneous coordinates are

~~~text
(ZL + XJ, HL − YJ, 2(XH + YZ)).
~~~

Substitute r = t/T and clear the factor (1396T)². This gives quadratics Pₓ, Pᵧ and D. Their coefficients in T², Tt and t² order are

~~~text
Pₓ   1117906717836720     938082390840     220085019
Pᵧ   −114726784278288     652213807728    −119305347
D       1324473818080       −620267928       −988036
~~~

For a printed integer z and coordinate P/D, form two gaps

~~~text
lower = 2·10¹⁰ P − (2z−1)D
upper = (2z+1)D − 2·10¹⁰ P.
~~~

With D positive, both gaps are nonnegative precisely when z is a nearest report. Strict positivity fixes a unique report. The multiply-through identities and the underlying curve expansion are checked in both languages.

Substitute t = i·10¹¹ + h. All ten coordinates have two sides. Nineteen sides stay strictly safe on −19 ≤ h ≤ 19, as do all five denominators. To prove positivity on a whole interval it suffices for f(x)=a+bx+cx² to check f(−m), a−cm² and f(m) are positive, with m > 0. The following identity includes the endpoints.

~~~text
4m² f(x) = (m−x)² f(−m) + 2(m−x)(m+x)(a−cm²) + (m+x)² f(m).
~~~

The [Python check](data.py) obtains the same conclusion independently by checking endpoints and any interior minimum.

## The twentieth side

Only the lower y edge of the fifth square needs separate treatment. At h = −d its gap is exactly F(d). On the interval that matters this is the worst admissible shift. In particular F decreases on [−19,∞), and F(18)>0>F(19). Below the positive root, every center is fixed, and the [ten-place proof](lean/BorrowedDigit.lean) applies to every possible selection.

For any failing budget take v = min(d,19). Move the fifth observation early by v while leaving the first four on time. The lower adjacent y report is then allowed. Its upper gap is −F(v), and its lower gap stays positive. This same argument covers arbitrarily large budgets because the chosen error remains within them.

The printed y can change from −86.1713483130 to −86.1713483131. At the exact boundary the true y is −86.17134831305. Allowing either report makes the inequality strict. If a specific instrument broke this tie toward the even last digit, it would retain the original report exactly there.

## The slip changes the inference

A change of cell is only a warning. To show a real loss of the conclusion, work in units of 1/(16·10¹⁰). In each new square take its center. Those five centers give a proper hyperbola. Now add (+7,−7), (−7,+7), (+7,−7), (−7,+7), (+7,−7) in time order. All five points remain strictly inside their squares, whose radius is eight. They give a proper ellipse.

The proof checks incidence, nonzero minor, nonzero determinant and opposite discriminants. It transports the negative discriminant to the admissible coordinate domain to contradict the original certificate. A separate nonemptiness statement supplies actual allowed choices at every budget.

The [independent fit](results/Agreement.txt) uses exact row reduction. The [Rust cross-check](results/Execution.txt) evaluates the two moving lines at 19,025 rational times in each profile. Neither the drawing nor the finite sample is used to assert a continuous bound.
