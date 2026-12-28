# The price of a corner

[Experiment](index.html) · [Proof map](MAP.md) · [Coordinates](examples/70-32.csv) · [Witnesses](examples/witnesses.json)

## Which histories are in play?

The earlier sunflower toy places two rotated golden-angle grids on overlapping equal disks. In the overlap, a pair closer than one third of the minimum spacing within either grid disappears and its midpoint is recorded. At 70% overlap and 32° rotation this gives 62 distinct reported locations. The unit used here is a thousandth of the radius. We retained the original CSV, including the two review indices. Only the two location columns enter the seam calculation.

Each partial report is a subset of this field, so the two-grid history can always explain it. We ask if the competing closure history can also explain it. Its seam consists of two straight finite arms sharing an endpoint. It can leave a gap anywhere on either arm. The observer receives no center, orientation, time or scale of the seam. A missing observation is allowed. The seam is not required to leave a continuous row of gaps.

We consider at most one bend. A straight continuation is allowed. Both maximizing witnesses for this field have a genuine noncollinear corner. The general bounds also cover two infinite, independent lines. The four-point obstruction is where requiring a common corner makes a difference.

## Sharp limits

Call the largest number of distinct reported positions that one permitted bend can meet M. A selection of size M can still be ambiguous, and every selection of size M + 1 defeats the seam. This is a guarantee for arbitrary subsets of this particular report. It is different from asking for one carefully chosen subset that defeats the alternative.

| Precision | Straight-line maximum | One-bend maximum M | Largest number of observations one can lose and still have a guarantee |
| --- | ---: | ---: | ---: |
| Exact recorded centers | 2 | 4 | 57 |
| Rounding squares | 4 | 7 | 54 |

Equivalently, a bent seam needs at least 58 exceptions to account for the full list of exact centers, or 55 for the rounding squares. These thresholds allow a seam to ignore arbitrary incompatible observations, not to move them outside their squares.

## Why two arms do not buy eight

Number the rows in [the original CSV](examples/70-32.csv) starting at zero after the header. The special quartet is

| Row | x | y |
| ---: | ---: | ---: |
| 11 | −510 | 228 |
| 2 | −249 | 168 |
| 22 | 131 | 80 |
| 57 | 623 | −35 |

The line 88x + 380y = 41726 meets all four squares. The paired scan proves the following stronger statement for **every** straight line.

> It meets at most three of these 62 squares, or all of its hits belong to the special quartet.

If each of the two arms gets four hits, each uses that same quartet and their union has size four. If one arm gets at most three, the union has at most seven. The count concerns distinct sites, so any gap at the corner counts once.

### Checking the quartet without sampling angles

For three reported centers p, q, r, let D be the determinant of q − p and r − p. If a line meets all three squares of width w then

~~~text
|D| ≤ w (|qx − px| + |qy − py| + |rx − px| + |ry − py|).
~~~

The earlier pinned **StripLaw** proves this necessary condition. It need not be sufficient. The new proof considers the first two hits p and q in a fixed scan order. Every later hit must pass the test with these anchors. If there is at most one candidate left, the whole line has at most three hits. Otherwise the certificate requires that both anchors and every surviving candidate belong to the marked quartet. **FlagLaw** proves that this finite check covers every possible line. **BottleneckLaw** turns the result into a bound on two arms.

The test is asymmetric in its first anchor. We found an order that reduces the number of extra candidates. The [trial verifier](crosscheck.py) checks that this order is a permutation of the original CSV. No point was removed. A more permissive order could fail to certify the optimum without changing which lines actually fit.

## A genuine bend reaches seven

Use the following integer pairs divided by 13,450. Coordinates use the same grid units as the table.

| Part | x numerator | y numerator |
| --- | ---: | ---: |
| Common corner | 8,882,240 | −580,059 |
| Outer endpoint of arm A | −6,860,495 | 3,065,627 |
| Outer endpoint of arm B | 1,324,875 | 5,723,105 |

Arm A reaches rows 11, 2, 22 and 57. Arm B reaches rows 50, 39 and 30. The arms meet inside the lens and open by approximately 26.79°. The opening is an attribute of this example. We have not minimized the required turn.

The [Lean](examples/BentTrial.lean) and [Rocq](examples/BentTrial.v) trials supply an exact point of contact for every selected square. A contact must be inside its square, collinear with the specified arm and between its endpoints in both coordinates. Both arms must use the same corner and have positive length. We also check that they are not collinear. The independent [Python calculation](check.py) clips each segment directly against all 62 closed squares using rational arithmetic.

The exact-center example is simpler. Use the corner (−238, 615), one arm ending at (356, 615) and the other at (−238, −622). The horizontal arm contains rows 42 and 53. The vertical one contains 10 and 34. Since the exact table has no collinear triple, any two lines meet at most four centers. Thus the right angle is sharp too.

## A different four can settle it immediately

Choose these four observations.

| Role | Row | x | y |
| --- | ---: | ---: | ---: |
| Inside | 14 | 14 | 85 |
| Outside | 19 | −645 | −238 |
| Outside | 61 | 635 | −320 |
| Outside | 52 | −74 | 850 |

Stand on either arm of a V. Extend that arm into a whole line. The other arm starts on this line and stays on one side. Every point touched by the V therefore lies on a supporting line of the set it touches. The inner gap fails this test in every direction.

For a normal (u,v), write N = |u| + |v|. If an arm touches the square centered at p and all the other touches are on the same side of its line, orient the normal so that every other center q must obey

~~~text
u px + v py ≤ u qx + v qy + w N.
~~~

Half the tolerance comes from each square. **HalfPlaneLaw** and **EdgeLaw** prove the requirement for actual finite segments. The trial substitutes all three outer centers. At width zero or one these inequalities cannot hold for any nonzero normal. There is also an independent check on all 256 ways to pick a corner of each of the four squares. The signed triangle areas stay strictly positive. They are affine in each coordinate individually, so this includes the interiors of the squares as well.

**TripleLaw** gives a constructive lower bound for every set of three observations. Use the first as the joint and go to the other two. Coincidences can be handled by extending an arm arbitrarily. Thus four is the exact minimum for a chosen report. Allowing two independent lines removes this obstruction. Just connect each of two pairs.

## Where the geometry enters the proofs

Both formalizations use integer observations, line normals and scaled contact points. A common positive denominator is part of the witness. The upper bounds use supporting lines extended from the two arms. For real lines, normalize the normal so that |u| + |v| = 1. Within each choice of signs, projection values are affine in a single parameter. Between changes in projection order, the width needed to cover a chosen finite set is affine. If the width fits, it therefore fits at some order boundary or axis. Such directions have integer representatives for the measured coordinates. The midpoint of the resulting projection range gives a line with doubled integer offset. This explains why the integer bound applies even if one permits arbitrary real arm directions. The four-point obstruction also has the direct real-plane triangle argument above.

The reduction to integer lines and the physical interpretation of an empty position are written arguments. The formal statements operate on the declared integer and rational model. A movable corner has two location coordinates and two independently selectable directions. These are parameter choices in a plane. They are not a theorem about the intrinsic dimension of an actual flower.

## Unresolved

[How much turning does seven require?](NEXT.md)
