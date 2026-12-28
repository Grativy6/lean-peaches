# Why fifty-two, and why thirty-one?

[Experiment](index.html) · [Assumptions and replay](README.md) · [Theorem routes](MAP.md)

## One question, nine possible losses

For a given design the adversary can erase one of its five x stamps or one of its four y stamps. The remaining observations must force a proper hyperbola. The proof uses [the original safety predicate](lean/Survival.lean) from the erasure study, including its real quantifiers. It works with the entire cell of each rounded time.

The positions below are translated by (−844,+87). Time is the fraction of maximum clearance, with the whole sweep occupying [0,1]. The original numerators and denominator are

~~~text
X(t) =   50815377200 + 1461588522072t + 1053987403t²
Y(t) =  502437894672 +  598250497992t −  205264479t²
D(t) = 1324473818080 −     620267928t −     988036t².
~~~

For horizontal changes the thresholds are 1,3,…,21 divided by 20. Vertical changes use 9,11,13,15 divided by 20. The rising parent crosses each threshold strictly within its unique twelve-place time cell. It is itself an admissible hyperbolic solution, so the universal result has a real example.

A candidate uses P/H and Q/H in the same frame. At a horizontal threshold w/20 with clock stamp j, the left and right time bounds are (2j−1)/(2·10¹²) and (2j+1)/(2·10¹²). A retained reading gives

~~~text
20P(left)  − wH(left)  ≤ 0
20P(right) − wH(right) ≥ 0.
~~~

The vertical test uses Q. These statements are linear in the unknown coefficients. [ExactCell](lean/ExactCell.lean) derives them from shared rounded labels. For the counterexamples strict signs and continuity provide actual crossing times inside the same cells.

## The winning side

Losing an x stamp leaves four x and four y. An earlier result already covers three or more x with all four y. The proof explicitly keeps a triple after each horizontal loss.

For each of the 52 candidate sets of five x events, the proofs derive the same five constraints from the x cells, writing H(t)=a+bt+ct².

~~~text
H(1200) < 0          |100b| < a          |50000c| < a.
~~~

Only the polynomial is evaluated at 1200. The last measured instant remains 1. Since a>0,

~~~text
360000 (b²−4ac) = (a+600b)² − aH(1200) > 0.
~~~

The common positive discriminant still allows a collapse onto a line. The other bounds let us constrain the positions at 0, 1/2 and 1. Nine different triples cover the 52 x selections. Each surviving y triple has its own bound.

| Time | Horizontal bound | Vertical bound |
| --- | ---: | ---: |
| 0 | x > 0.038336 | y < 0.379360 |
| 1/2 | x < 0.590496 | y > 0.605286 |
| 1 | x > 1.143192 | y < 0.831284 |

Consequently 100000Q−40903P−36372H has signs −,+,−. As x increases, no straight path can alternate across that line twice. The signed area argument certifies an invertible coefficient matrix. With the positive discriminant this gives a proper hyperbola for every admissible competitor. The exact inequalities are in [FarSide](lean/FarSide.lean) and [Landmarks](lean/Landmarks.lean).

## The losing side

One rival motion that matches seven x stamps, Y1, Y2 and Y3 defeats every five-element subset of those seven x stamps when Y4 is erased. The same idea works with six, eight or nine matching x stamps. The failure sets overlap, so adding their sizes would double-count some misses.

We used 31 explicit choices of (P,Q,H). The two formalizations check positivity, strict increase, the nonzero conic determinant, negative discriminant and all needed crossing signs for each motion. [The integer coefficients](examples/evidence.json) are stored in ascending powers of t.

## Exhaustion

A mask has eleven bits. Its least significant bit means X1, the next X2, and so on. The y choices are fixed. For each mask from 0 through 2047 the provers check an exclusive alternative.

1. It contains a listed winning quintet. Keeping more x observations preserves the guarantee.
2. It is contained in a listed losing set. Its ellipse survives the omission of Y4.

Neither decision assumes that the search found every candidate. Exhaustion is a theorem of the finite table. The geometry proves that membership on the first side really means success and membership on the second supplies a rival.

There are 462 distinct masks of weight five. The first side at weight five coincides with membership in the explicit list of 52. The other 410 have actual elliptical witnesses. The theorem `count_law` also quantifies over any correct Boolean implementation of that same decision.

## Why no smaller collection of counterexamples works

We marked 31 five-x misses. Even after losing one x they keep a sufficient triple alongside every y. Any rival that spoils one of these records must therefore erase a y and match all its x stamps.

For any two different marked misses, the union of their x stamps contains one of the 52 winners. If one trajectory spoiled both, it would fit all x stamps of the union. It would also match the surviving y stamps of the first record. That contradicts the winning guarantee, even if different erasures were proposed for the two records.

There are 465 such pairs. [HardCases](lean/HardCases.lean) proves that no eligible rival can serve two of them. [ThirtyOne](lean/ThirtyOne.lean) uses this separation to charge each marked miss to a different member of any covering list. The existing 31 ellipses provide the matching upper bound.

The minimum counts whole rival trajectories. It does not count proof steps or the number of possible ellipses.
