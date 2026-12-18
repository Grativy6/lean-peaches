# Nine arrows, one center

[Try the construction](index.html) · [Why eight fail](LOWER.md) · [Proof map and reproduction](../MAP.md)

18 December 2026 · Christopher Pang with Hearthline Codex · [All four studies](../README.md)

**The minimum is nine.** Nine work by splitting two arrows. The lower bound is a computer-assisted proof. It actually rules out eight even for the three solids consisting of a dodecahedron, an icosahedron and an octahedron.

## What counts as one drawing?

Pick a single list of nonzero vectors in $\mathbb R^3$, all of the same Euclidean length. A group is a nonempty set of chairs. Add its vectors once each. The available points must contain the vertices of regular copies of the five solids, all with the same center. The sizes and orientations of the solids are free. Unused points and shared vertices are allowed. There is no per-solid translation or adjustment of the vectors.

The calculation for eight allows the empty group too, making the exclusion stronger. A design with fewer chairs could be padded to eight by adding unused equal arrows. The statement concerns vertex sets, not the convex hull of every available sum.

## The construction

Write $\phi=(1+\sqrt5)/2$, $p=\phi-1$ and $L=\phi+2$. All nine arrows will have length $\sqrt L\approx1.902113$. The common center is $M=(1,1,1)$.

Start with six vectors, grouped into the pairs HB, CD and EF.

| Letter | Arrow |
| --- | --- |
| H | $(0,1,\phi)$ |
| B | $(0,1,-\phi)$ |
| C | $(\phi,0,1)$ |
| D | $(-\phi,0,1)$ |
| E | $(1,\phi,0)$ |
| F | $(1,-\phi,0)$ |

Their total is $2M$. Measured from M, each pair supplies a choice of a signed unit coordinate or a signed long coordinate $\phi$ on a different axis. The three long choices form the cube $(\pm\phi,\pm\phi,\pm\phi)$ and its four alternating corners form a tetrahedron. Combining a long and short contribution on the same axis gives $\phi^2$. This supplies the signed cyclic rotations of $(0,\phi,\phi^2)$ for the icosahedron and $(0,\phi^2,1)$ for the twelve other vertices of the dodecahedron. Add the eight cube corners to complete the dodecahedron.

### Seven make room for the octahedron

Replace H by two shorter vectors A and G. Put

$$
k=\frac{-p+\sqrt2\,\phi}{3},\qquad
l=\frac{-\phi-\sqrt2\,p}{3},\qquad
A=(0,k,p+l),\quad G=(0,1-k,1-l).
$$

Their sum is H. For the four shapes above, select both or neither in place of H. In contrast, the groups ABCDEF, ABCD and ACDE have centered sums

$$
u=(1,k,l),\qquad v=(-1,k,l),\qquad w=(0,k+p,l+\phi).
$$

The identities $k^2+l^2=1$ and $pk+\phi l=-1$ make these three vectors pairwise perpendicular with squared length 2. The complementary groups give their negatives. This is the octahedron, with the very same center M. Only A and G have the wrong length.

### Nine equalize the lengths without moving a corner

Both short arrows lie in the yz-plane. For each $a=(0,y,z)$ in $\{A,G\}$, use two new chairs with arrows

$$
a_1=\left(+\sqrt{L-\tfrac{y^2+z^2}{4}},\tfrac y2,\tfrac z2\right),\qquad
a_2=\left(-\sqrt{L-\tfrac{y^2+z^2}{4}},\tfrac y2,\tfrac z2\right).
$$

The square roots exist. For example $|k|,|l|\le1$ and $0<p<1$ bound both squared lengths by 8, whereas $4L>8$. Each new squared length equals L. The opposite x-components cancel, so $a_1+a_2=a$.

Select both replacement chairs for every old occurrence of a and leave both out otherwise. This preserves **every** old sum, including the total. All 50 vertex appearances and all 38 distinct groups survive. The five untouched chairs B through F and the four new ones give exactly nine equal arrows. Other subsets are allowed and irrelevant to the construction.

In the interactive page, move the slider. The two green segments for each pair change length while their combined displacement stays fixed. Only the 100% position requires them to equal the other five arrows. Turn on **Show all five** for a common view at one scale. The individual views fit each solid to the screen.

## What makes eight hard?

For the previous eight-chair drawing, the octahedron was centered at $(2/3,2/3,2/3)$ while the other four were centered at M. That one failed construction cannot rule out other designs. The [lower-bound proof](LOWER.md) permits arbitrary real arrows, including coincidences and alternative encodings of a vertex. It separates the ordinary midpoint from all other possible centers. The [replay](check/replay.py) checks both.

The [Lean construction](construction/Nine.lean) checks the count, equal lengths and preservation of centered sums with the earlier [vertex masks](construction/Seven.lean) and [coefficient calculations](construction/Split.lean). The eight-arrow exclusion uses a mathematical reduction plus executable case checks. There is no end-to-end Lean theorem of minimality.

## Next constraint

These solids are regular at their own scales. [A single common edge](../edge/README.md) forces distinct radii and disjoint vertex sets. Requiring different sums for every possible group would be another condition.
