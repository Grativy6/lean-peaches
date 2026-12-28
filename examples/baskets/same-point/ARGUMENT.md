# Keeping all the slips of paper

[Experiment](index.html) · [Result](README.md) · [Proof route](MAP.md)

## The order of the choices

There are three steps.

1. Fix one proper ellipse for the whole experiment.
2. For any true position on the moving bend, choose one point on that ellipse.
3. Now let the reader request any or all decimal reports from zero through six places, with a separate choice for each coordinate.

The two points admit exactly the same reports. The key change is that the rival point comes before the precision request. Even if an observer keeps the entire bundle, the curve type remains open.

## A single grid for every comparison

One grid unit is 0.001 of the simulated disk radius. Keep these original axes. At decimal precision n, the closed interval for reporting i/10ⁿ is bounded by (2i−1)/(2·10ⁿ) and (2i+1)/(2·10ⁿ). All such boundaries, for n ≤ 6, belong to the lattice of spacing 1/2,000,000.

We prove something slightly stronger. The paired points have the same relationship to **every** line of this lattice in each coordinate. Each coordinate is below, equal to or above each cut in exactly the same cases. Equality matters at ties.

The stronger condition contains extra cuts. The ellipse from Every square fails the stronger lattice test in seven rows. Those rows alone would not disprove its original claim. Here we supply a new fixed ellipse that passes every row.

## Two conics

Use F(X,Y,Z) = aX² + bXY + cY² + dXZ + eYZ + fZ².

| Coefficient | True hyperbola | New rival ellipse |
| --- | ---: | ---: |
| a | 290 | −217965913270000 |
| b | −1623 | −2625740000000000 |
| c | −245 | −36910000000000000 |
| d | −198825 | 7903944368324118600 |
| e | 274110 | −23137869563400000000 |
| f | −131857839 | −8435200618331819340687 |

The new rival was found by changing the quadratic correction in coordinates near the arc. With U = (1000000(y+86.3949) − 409034(x−844.59))/120 and V = 2(x−844.59), take 1000000 times the parent polynomial at Z=1 and add −26U² + (7/2)UV − 17U + V − 1/2. Clear denominators and remove a positive common factor.

Both formalizations check that the parent vanishes on the joint trajectory, parametrized by clearance fraction r in [0,1]. They derive the coordinate ratios from the two pivot arms, using a positive denominator. The x range is contained in [844,846], the y range in [−86.620651,−86.168726]. All vertices needed for the comparison lie in the wider rectangle [838,852] × [−89,−84].

## The finite certificate

A lattice vertex has integer homogeneous coordinates (u,v,2000000). The relevant row indices run from −173241303 through −172337451 inclusive. Exactly 903,853 rows are covered by [1,164 strips](examples/strips.csv).

Each strip uses integers a, m, b with a and m positive. On its interval of rows the lines X = av+b and X = av+b+1 at Y = mv and Z = 2000000m bracket a root of each conic. Both values on the first line are strictly negative and both values on the second are strictly positive. For each line, the homogeneous quadratic on a segment is a combination of two endpoint terms and one mixed term with nonnegative weights. Check all three terms with the same strict sign. The entire interval follows.

Both forms increase in x on the enclosure. Every integer u obeys either mu ≤ av+b or mu ≥ av+b+1. This leaves no untested column between the lines. The two proof books check the eight trees, their integer cuts and their row coverage. The [Python reconstruction](data.py) and [Rust bisection](reader/rows.rs) independently test the row crossings.

## Including points exactly on a grid line

For a true coordinate between consecutive grid lines, take that open interval. For a coordinate on a grid line, take the singleton containing only that coordinate. Their product is an open rectangle, a horizontal segment or a vertical segment, with singleton coordinates preserved. Both coordinates cannot be singletons because the parent never vanishes at a lattice vertex in the enclosure.

The parent increases to the right and decreases in the positive y direction. At one end of the descending diagonal its value is nonpositive and at the other end nonnegative. The vertices have strict signs, so both inequalities are strict. The ellipse has the same signs. By continuity a point of the ellipse lies between those ends.

Any coordinate that was exactly on a grid line stays there. Any coordinate strictly between two lines remains strictly between them. Thus this one point preserves every comparison for each axis. Substituting the decimal cuts gives both directions of agreement on every allowed report.

## Why the opening box shrinks

With one six-place print pinned, any coarser rounding boundary cutting its interior must run down its center in that axis. It is an integer multiple of a millionth and the interval has width one millionth. A second distinct coarser boundary cannot cut the same interior. This is why the area in the lab can stay whole, halve or quarter.

At r = 0.4264 the six-place coordinates are (844.509155, −86.427965). The five-place coordinates are (844.50916, −86.42796). The latter remove half the width and half the height. The lab chooses the same rival point by bracketing a zero on a lattice diagonal. Its printed twelve-place coordinates serve as a magnified comparison, outside the promise of six-place agreement.
