# The two times outside the sweep

[Lab](index.html) · [Formal checks](MAP.md) · [Replay](README.md)

## The experiment

The time t is the exact fraction of maximum clearance. Coordinates use the original grid units. The parent motion is X(t)/D(t), Y(t)/D(t). Its coefficients, in increasing powers of t, are

| Polynomial | Constant | Linear | Quadratic |
| --- | ---: | ---: | ---: |
| X | 1117906717836720 | 938082390840 | 220085019 |
| Y | −114726784278288 | 652213807728 | −119305347 |
| D | 1324473818080 | −620267928 | −988036 |

An x reading says P(t)/H(t) = X(t)/D(t). A y reading says Q(t)/H(t) = Y(t)/D(t). The unknowns P,Q,H are quadratics or lower degree, H positive on [0,1]. The scores m,n count distinct times on each axis. A winning set forces both functions on the whole interval. It need not fix the arbitrary overall scale of the three polynomials.

## Where eight comes from

Fix the constant coefficient of the denominator. That leaves eight directions of change, three for each numerator and two for the denominator. Each scalar reading imposes one homogeneous linear equation on the change, after clearing denominators.

With fewer than eight equations there is a nonzero direction satisfying all of them. One proof keeps eight unit vectors. When a test sees a surviving vector, use that vector to cancel the test in all the others, then discard it. The remaining vectors retain their separate unit coordinates. At least one survives seven tests.

The direction has to give a legal motion. If its denominator change is at + bt², add the change to a copy of the parent multiplied by 1+|a|+|b|. As D exceeds one on [0,1], the resulting denominator stays positive. If the functions were still identical, the recovery argument below would force all coefficient changes to be proportional to the parent. The zero constant change in the denominator rules that out.

Either axis with fewer than three observations has an even simpler escape. Add a monic quadratic with those observation times among its roots to that numerator alone.

## Five and three

Form F = PD−XH and G = QD−YH. Each has degree at most four. If F vanishes at five distinct times it vanishes identically. The coefficient equations for X and D then force P and H to be the same scalar multiple of X and D. Three distinct y times force Q by quadratic interpolation. This is the earlier clock calculation, included here.

## Four and four

D has real roots L between −1550 and −1500 and R between 880 and 890. At these two times X has the same positive sign and Y has opposite signs. The proof only uses polynomial evaluations there. **The motion itself is never evaluated at a pole.**

If F is nonzero and has four distinct roots in [0,1], its factorization is a nonzero constant times the four linear factors. Consequently F(L)F(R) is positive. The same is true for G if it too is nonzero.

At either root of D the identity FY = GX holds. Multiplying the two identities would equate a strictly negative number and a strictly positive one. So F or G vanishes identically. If G is zero then H vanishes at both exterior roots because Y does not vanish there. This gives F two extra roots to go with its three or more interior readings (endpoints allowed). F is now identically zero and the five-and-three coefficient argument applies. This also covers three x and five y.

## What one decimal place supplies

The true coordinates increase and pass eleven horizontal-coordinate thresholds and four vertical-coordinate thresholds. An exact transition time reveals the coordinate at that instant. Keeping only selected such equalities yields the observation rule used here.

| x | y | Ways to pick eight | Determine? |
|---:|---:|---:|---|
| 4 | 4 | 330 | Yes |
| 5 | 3 | 1,848 | Yes |
| 6 | 2 | 2,772 | No |
| 7 | 1 | 1,320 | No |
| 8 | 0 | 165 | No |

So 2,178 of 6,435 sets of eight win. Of all 32,768 subrecords, 7,760 win and 1,486 still win after any one erasure. Nine is the smallest such size. All 462 minimal robust choices have five x and four y.

The formal proof supplies the rule for all times. The finite totals come from the rule and the [interval calculation](data.py). We bracket each wall time to one unit in 10⁴⁸ using integer arithmetic. All 2,178 positive cases have an eight-row determinant interval excluding zero. For the remaining cases a zero-containing interval alone would be inconclusive. The numerator perturbation proves failure. The [Rust reader](reader/subsets.rs) counts successful eights inside every mask from valid axis tags and the proved count rule. It takes no measurements itself.
