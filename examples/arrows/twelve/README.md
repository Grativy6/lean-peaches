# Twelve arrows, one ruler

[Turn the six new arrows](index.html) · [Why the 32 patterns fail](SEARCH.md) · [Checks and replay](MAP.md)

18 December 2026 · Chris Pang asked Hearthline_Codex-Math to try every one of the [32 overlap and length patterns](../hinge/REMAINDER.md).

**All 32 fail. Twelve work.** This gives an exact minimum of twelve when we keep the original six directions, the center halfway along their total, and their prescribed scale relative to the common edge.

With the starting directions and center free, the twelve-arrow example still works. It improves the upper bound from thirteen to twelve. The [earlier lower bound](../nine/PROOF.md) gives the remaining interval **10 through 12** for the unrestricted problem.

## The idea

The six starting arrows give us a cube and a dodecahedron. The other three solids need particular shifts of the points already available. We can get four useful shifts by making **three pairs** of new arrows.

Look along the diagonal $(1,1,1)$. Each pair looks like one arrow. The three arrows seen this way close a triangle. From the side, one member of each pair goes up the diagonal and the other goes down. Choose one member of each pair. The triangle still closes, so the entire net displacement is along the diagonal. The three choices of sign decide how far.

In the [drawing](index.html), try **a, c, f** for the first three tetrahedron corners. Switch to **b, c, e** for the last one. Press **Spin**. The six new arrows move and all 50 chosen corners remain in place. Reversing all three choices gives the opposite shift and, for the tetrahedron, the reflected drawing.

![A corner of the tetrahedron reached by the three colored arrows](twelve.png)

## One exact construction

A point is a sum of a nonempty subset of a fixed list of arrows in ordinary three-dimensional space. Use each arrow at most once per point. We allow different subsets to reach the same point and leave other points unused. All twelve arrows have the same nonzero length.

Let $\phi=(1+\sqrt5)/2$, $p=\phi-1$ and $D=(1,1,1)$. Choose edge length **2** for all five regular solids. This multiplies the earlier search units by $\phi$. Set $L=1+\phi^2=(5+\sqrt5)/2$. Every arrow has length $\sqrt L$.

| Arrow | Vector |
| --- | --- |
| 1 | $(0,\phi,-1)$ |
| 2 | $(0,\phi,1)$ |
| 3 | $(-1,0,\phi)$ |
| 4 | $(1,0,\phi)$ |
| 5 | $(-\phi,1,0)$ |
| 6 | $(\phi,1,0)$ |

Subtract the common center $C=(0,1+\phi,\phi)$ when reading vertex positions. This is half the sum of the six arrows above and also half the total of all twelve. Write H for the 64 centered sums of the first six, temporarily including the empty subset.

### What the shifts need to do

Start with the triangle in H given by the cyclic permutations of $(0,p,\phi)$. Its edge is 2. Its center is $(\sqrt5/3)D$. As a face of an octahedron it needs to be at $(\sqrt2/3)D$. So shift by $qD$ with

$$
 q=\frac{\sqrt2-\sqrt5}{3}.
$$

For the tetrahedron, take the cyclic permutations of $(-1,p,0)$ in H. Their center is $((p-1)/3)D$. It needs to move to $(\sqrt2/6)D$. The remaining vertex starts at $-\phi D$ and needs to move to $-(\sqrt2/2)D$. The two shifts are $b_0 D$ and $c_0 D$ where

$$
 b_0=\frac{1+q}{2},\qquad c_0=\frac{1-3q}{2}.
$$

Now the useful coincidence is

$$
 \boxed{q+b_0+c_0=1}.
$$

One unit of D is the shift needed for six tips of the icosahedron. Its negative supplies the other six.

### How to make all four shifts

Choose three signed heights

$$
 u=\frac{1+3q}{4},\qquad v=\frac{1-q}{2},\qquad w=\frac{1-q}{4}.
$$

Take three vectors $A,B,G$ perpendicular to D with $A+B+G=0$ and squared lengths $r_1=L-3u^2$, $r_2=L-3v^2$, $r_3=L-3w^2$. The factor three is $\|D\|^2$. Use these six new arrows.

| Pair | First arrow | Second arrow |
| --- | --- | --- |
| a, b | $A+uD$ | $A-uD$ |
| c, d | $B+vD$ | $B-vD$ |
| e, f | $G+wD$ | $G-wD$ |

For a concrete choice let $E=(1,-1,0)/\sqrt2$, $F=(1,1,-2)/\sqrt6$. Set

$$
 t=\frac{r_3-r_1-r_2}{2\sqrt{r_1}},\qquad
 A=\sqrt{r_1} E,\qquad B=t E+\sqrt{r_2-t^2}F,\qquad G=-A-B .
$$

These square roots are real. For example, the [Lean bounds](Sideways.lean) put $144r_1$ between 500 and 530, $144r_2$ between 320 and 370, and $144r_3$ between 455 and 500. Consequently $(r_3-r_1-r_2)^2<4r_1r_2$. This checks the part of the construction that has to fit in the two dimensions perpendicular to the diagonal.

| Chosen extras | Shift | Corners supplied |
| --- | --- | --- |
| None | $0$ | Cube and dodecahedron |
| a + c + e | $D$ | Six icosahedron tips |
| b + d + f | $-D$ | The other six tips |
| a + d + e | $qD$ | One octahedron face |
| b + c + f | $-qD$ | Its opposite face |
| a + c + f | $b_0D$ | Three tetrahedron corners |
| b + c + e | $c_0D$ | The fourth tetrahedron corner |

For instance, one tetrahedron corner is $1+2+3+a+c+f$ and its apex is $5+b+c+e$. The numbers label the first arrows. The [integer masks](twelve.log) list one nonempty group per corner, with arrow 1 in the lowest bit and f in the highest. [The certificate](witness.json) also stores the coordinates, edges, ordered faces and alternate groups.

## What was checked

| Solid | Corners | Edges | Faces | Squared radius |
| --- | ---: | ---: | ---: | --- |
| Tetrahedron | 4 | 6 | 4 | $3/2$ |
| Octahedron | 6 | 12 | 8 | $2$ |
| Cube | 8 | 12 | 6 | $3$ |
| Icosahedron | 12 | 30 | 20 | $(5+\sqrt5)/2$ |
| Dodecahedron | 20 | 30 | 12 | $3\phi^2$ |

The centered cube is $(\pm1,\pm1,\pm1)$. The dodecahedron is the box $(\pm\phi,\pm\phi,\pm\phi)$ and signed cyclic placements of $(0,1,1+\phi)$. The icosahedron uses the signed cyclic placements of $(0,\phi,1)$. The other two were built above. The [exact verifier](twelve.py) checks supporting planes, polygon diagonals, incidences and all 90 edges. [Lean and lean4lean](lean.log) check the witness sums, distances, real geometric realization and several bounds used in the lower-bound argument. The full interval search is a separate computer-assisted proof.

There is also a check across **all rotations** of the three pairs about D. For any subset, its position has form $P+iA+jB$, with P fixed. To hit a given target X, $X-P$ must be perpendicular to D and have squared length $i^2 r_1+j^2 r_2+ij(r_3-r_1-r_2)$. The verifier tries all 4,096 subsets including the empty one. Only the already listed groups are possible, and all work at every angle. In particular the cube and dodecahedron corners have two histories each, using none or all of the extras. The other 22 selected corners have one each. Every individual arrow is required by at least nine selected corners. Dropping an arrow from this particular family cannot preserve these targets.

## Unresolved

Could a different choice of the initial six directions, their scale relative to the ruler, or the way the center is established give a ten- or eleven-arrow solution? The fixed-frame exclusion does not answer that question.
