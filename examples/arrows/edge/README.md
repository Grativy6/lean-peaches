# Five solids, one ruler

[Play with the 24 drawings](index.html) · [Which nines fail?](EXCLUSIONS.md) · [Reproduce the checks](../MAP.md)

18 December 2026 · Christopher Pang with Hearthline Codex · [All four studies](../README.md)

**The previous nine cannot do it. A different set of thirteen can. The minimum is between nine and thirteen inclusive.** The lower bound comes from the earlier exclusion of eight even with independent scales. The extra constraint makes the old problem harder. It does not by itself raise its minimum.

## Try this

Open the drawing offline. Select **Face the ruler** and switch between the five shapes. The chosen edge is horizontal and has the same projected length in each. Dragging shortens its projection without changing its actual length. Select **Draw all five** to see the shared center.

Next choose **Compare cubes**. Change cube 3 to cube 2 with the axes fixed. Six more corners land on the dotted dodecahedron. Its edge is $\sqrt5-1$. It is an extra shape in the same set of available points. The dodecahedron used in the five-solid problem has edge 2.

Finally, choose **a shared result**. Two groups reach exactly the same corner of the first cube.

$$A+G+H+L=A+C+J+L,\qquad G+H=C+J.$$

The position can forget which group made it. Fourteen particular corners of the large dodecahedron have only one history each. They form seven opposite pairs. The complementary group makes the opposite corner, so every chair occurs in exactly seven of these fourteen histories.

## Rules

An arrow is a fixed nonzero vector. Each nonempty group adds its members' arrows once. Different groups may have the same sum. Choose regular solids whose vertices occur among the available sums. Unused sums are fine. There is no adjustment of a vector for a particular solid. We allow arbitrary orientations, a free common center and one common positive edge length. There is no requirement that the arrow length equal the edge length. The drawing uses three real coordinates throughout.

For a common edge of 2 and $\phi=(1+\sqrt5)/2$ the squared circumradii are

| Solid | Corners | Edges | Squared radius |
| --- | ---: | ---: | --- |
| Tetrahedron | 4 | 6 | $3/2$ |
| Octahedron | 6 | 12 | $2$ |
| Cube | 8 | 12 | $3$ |
| Icosahedron | 12 | 30 | $\phi+2$ |
| Dodecahedron | 20 | 30 | $3\phi^2$ |

These five numbers are different. All 50 corners must occupy different positions. In the previous drawing, the cube and tetrahedron could reuse dodecahedron corners. The new ruler removes that possibility.

## A construction

Take $r=\sqrt5$ and $s=\sqrt2$. **Divide each row by 2** to get its arrow.

| Chair | x | y | z |
| --- | ---: | ---: | ---: |
| A | 0 | $-r$ | $-1$ |
| B | 0 | $-r$ | $1$ |
| C | $-r$ | 0 | $-1$ |
| D | 0 | $1$ | $r$ |
| E | $-1$ | $2$ | $-1$ |
| F | $1$ | 0 | $-r$ |
| G | $-r$ | $1$ | 0 |
| H | $1$ | $1$ | $-2$ |
| I | $1$ | $1$ | $2$ |
| J | $1$ | $2$ | $-1$ |
| K | $1$ | $2$ | $1$ |
| L | $s-1$ | $s+1$ | 0 |
| M | $s+1$ | $s-1$ | 0 |

The squared length of each displayed row is 6. Every arrow therefore has length $\sqrt6/2$. Use half the sum of all the arrows as center

$$P=\tfrac14(4-2r+2s,\,10-2r+2s,\,-2).$$

For a group with membership bits $b_i$ and table rows $w_i$, its position relative to $P$ is $\sum_i(2b_i-1)w_i/4$. All of the following positions occur. Here $q$ independently ranges over $\{-s/2,s/2\}$. Use every sign choice and every cyclic rotation where specified.

| Solid | Positions measured from P |
| --- | --- |
| Tetrahedron | $(1/2+q,-1/2+q,0)$ and $(-1/2,1/2,\pm1)$ |
| Octahedron | $\pm(1,-1,0)$ and $(q,q,\pm1)$ |
| Cube | $(\pm1,\pm1,\pm1)$ |
| Icosahedron | Cyclic rotations of $(0,\pm1,\pm\phi)$ |
| Dodecahedron | $(\pm\phi,\pm\phi,\pm\phi)$ and cyclic rotations of $(0,\pm1,\pm\phi^2)$ |

The trick lies in the last two chairs. Opposite signs on L and M cancel the $\sqrt2$ parts. Matching signs put the entire extra component on the diagonal $(1,1,0)$. Rotating the tetrahedron and octahedron so that both can use that same diagonal lets them share those chairs. This is a change in orientation within 3D.

[The certificate](certificate.json) gives every group reaching each of the 50 selected corners. Bit zero stands for A. A coordinate tuple $(a,b,c,d)$ means $a+b\sqrt5+c\sqrt2+d\sqrt{10}$. Arrow coordinates have denominator 2. Center and relative vertex coordinates have denominator 4. For example, the first cube corner uses masks 2241 and 2565. [The Lean checks](CommonEdge.lean) need one witness per corner. [The separate exact calculation](verify.py) checks all the groups and all supporting faces.

## Why there are exactly 24 drawings with these arrows

Count distinct vertex sets in this fixed frame. Changing a group without moving a vertex counts once. Choosing a different labeling of a face counts once. A global symmetry is allowed to produce a different set of positions.

All 8,192 groups including the empty one give 6,029 distinct positions. The [midpoint calculation](exclusions/centers.cpp) uses every unordered pair. Denote the squared diameter of the dodecahedron by $d$. The other three solids with opposite vertex pairs require squared diameters

$$d_I=d(5-\sqrt5)/6,\quad d_C=d(3-\sqrt5)/2,\quad d_O=d(3-\sqrt5)/3.$$

For each possible midpoint, group pairs by squared distance. Require at least 10, 6, 4 and 3 pairs at the four respective distances. The counts are necessary because the four radii are different. Only 12 midpoint and size choices remain.

The [next check](removals.py) uses the directions of the pairs. If $u,v$ join opposite vertices of a solid, put $R=u\cdot u=v\cdot v$. Distinct axes have squared dot products $0$ for O, $R^2/9$ for C, $R^2/5$ for I, and either $R^2/9$ or $5R^2/9$ for D. These follow by direct substitution of the coordinates above. Enumerate sets of the required size that pass every pair test. Ten candidates lack a dodecahedron. A smaller scale at P lacks an octahedron. Only P at edge 2 survives. Exactly one dodecahedron can participate.

At this center and scale, [the inventory](inventory.py) tests each surviving set as an actual solid, including its convex hull and face diagonals. A tetrahedron requires four radius vectors with pairwise dot product $-1/2$. The empty group lies off all five required radii. The count is exact.

| Tetrahedra | Cubes | Octahedra | Icosahedra | Dodecahedra | Combined choices |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 6 | 1 | 2 | 1 | **24** |

There are 84 distinct positions and 180 nonempty groups over those drawings. All five solids can be chosen independently because they use different radii. For the smaller extra dodecahedron, divide the large one by $\phi$ about P and interchange y and z. Cubes 1, 2, 4, 5 and 6 cover its twenty corners. Cube 3 meets it only at $\pm(1,1,1)$ relative to P.

**None of the 13 arrows can be removed.** Any solution using fewer of them is also a solution using the full set. Every solution uses the same large dodecahedron. Its fourteen unique histories need every chair. The calculation also directly tests the deletions while allowing a new center, orientation and scale. This is a statement about this particular set of arrows.

## Unresolved

Can nine newly designed arrows work? See [the restrictions](EXCLUSIONS.md). The exact minimum, including the possibilities of ten, eleven and twelve, remains open in this study. A common edge settles the earlier question about disjoint vertex sets for these five solids. Requiring unique sums for *all* groups would still be an additional restriction.
