# Turn the icosahedron

[Try the five turns](index.html) · [Proof](PROOF.md) · [Checks and replay](MAP.md) · [Previous question](../nine/TEN.md)

18 December 2026 · Chris Pang asked Hearthline_Codex-Math to turn the icosahedron in the six-plus-four experiment.

**A quarter-turn works for three solids. No orientation completes all five from this starting configuration.** The [unrestricted minimum](../README.md) is between ten and twelve.

We keep the first six arrows, the center of their subset sums and the common edge length fixed. For each possible orientation we can choose **four fresh arrows of the same length**. Once chosen, those ten stay fixed for all the solids. Each group uses each arrow at most once. A corner needs at least one nonempty group. No uniqueness is required.

## The three squares

On the [drawing](index.html), try **90°** and select **a + c + d**. Four points of the starting pattern move together. Two other groups finish the twelve corners of the icosahedron.

Now switch to **Three squares**. At exactly the octahedron radius we have twelve points, twice as many as we need. They are the midpoints of the twelve edges of our original cube. Join nearest neighbors and the result is a **cuboctahedron**.

![Cube edge midpoints and the selected square](cage.png)

Those points also make three squares through the center. Every square has the requested edge length. Select **Try to add the missing poles**. An octahedron could use any one of those squares if the two points on its perpendicular axis were available. All six possible poles are missing.

There is no hidden alternative orientation. Six lines join the twelve points in opposite pairs. Each is perpendicular to exactly one other line. An octahedron needs three mutually perpendicular lines. And among all 1,024 groups, even including the empty one, **none reaches the tetrahedron radius** in this example.

## An exact set of ten

Use $\phi=(1+\sqrt5)/2$, $p=\phi-1$ and $s=\sqrt{p^2+1/2}$. The common arrow length is $\sqrt{1+p^2}$. The ruler is $2p$. These are the actual arrows, in the order used in the [group records](witness.log).

| Arrow | $x$ | $y$ | $z$ |
| --- | ---: | ---: | ---: |
| 1 | 0 | 1 | $-p$ |
| 2 | 0 | 1 | $p$ |
| 3 | $-p$ | 0 | 1 |
| 4 | $p$ | 0 | 1 |
| 5 | $-1$ | $p$ | 0 |
| 6 | 1 | $p$ | 0 |
| a | 0 | $-p$ | $-1$ |
| b | $s$ | $1/2$ | $-1/2$ |
| c | $s$ | $-1/2$ | $1/2$ |
| d | $-s$ | $1/2$ | $1/2$ |

The center is $(0,\phi,1)$, half the sum of the first six. Relative to it, the first six already supply the cube $(\pm p,\pm p,\pm p)$ and the dodecahedron $(\pm1,\pm1,\pm1)$ together with the signed cyclic placements of $(0,p,\phi)$.

Start with an icosahedron whose lines are the first six arrow directions. A quarter-turn around the vertical axis exchanges the two horizontal coordinates up to sign. The three new rectangles follow from three shifts of the same 64 points.

| Group | Shift | Four resulting corners relative to the center |
| --- | --- | --- |
| b + d | $(0,1,0)$ | $(0,\pm p,\pm1)$ |
| c + d | $(0,0,1)$ | $(\pm1,0,\pm p)$ |
| a + c + d | $(0,-p,0)$ | $(\pm p,\pm1,0)$ |

The two signs in a row vary independently. Each corner has a particular starting group of the first six arrows. The square root $s$ cancels in all three shifts. The exact sum check finds **1,024 distinct positions** including the empty one.

## All orientations

A [finite reduction](PROOF.md) covers arbitrary real orientations and arbitrary choices of the four extra arrows. Two corners using the same group of extras reveal a difference from the six-arrow pattern. A successful design must reveal two nonparallel differences this way. Those leave 52 possible placements before the final tests. The symmetries of the starting pattern reduce them to five families.

| Representative turn | Placements | Fewest shifts to cover I, before enforcing arrow lengths | What happens |
| --- | ---: | ---: | --- |
| 0° | 1 | 2 | The [earlier check](../nine/TEN.md) rules out a joint completion |
| 26.565° | 30 | 7 | At most four shifts can be useful in a possible completion |
| 41.810° | 10 | 4 | The required shifts violate equal lengths |
| 63.435° | 6 | 4 | Two pentagons and two tips can be supplied. No eligible opposite pair survives at the octahedron radius |
| 90° | 5 | 3 | Three rectangles work. The six possible octahedron axes form three separate perpendicular pairs |

The last two rows describe the cases still eligible after removing designs whose entire coordinate field already forbids the octahedron. The angles label representatives. Other orientations in the same families can turn about different axes.

## One more arrow

For every successful **genuinely turned** I placement in this experiment, the ten arrows have coordinates in a field containing $\sqrt5$ but missing $\sqrt2$. The [last part of the proof](PROOF.md#one-more-arrow) shows that **appending one arrow of any length cannot rescue such a list**, even if we choose all the groups, the center and the common edge length again. This extra conclusion excludes the aligned case from its hypotheses.

The formal checks cover the explicit example and core algebraic identities. The general conclusions also require a written reduction and exact programs.

## Unresolved

The [five-extra-arrow study](../hinge/README.md) uses the eleventh arrow from the start. The [later exclusion](../twelve/SEARCH.md) is for the fixed frame. A redesign of the starting frame may still work with ten or eleven.
