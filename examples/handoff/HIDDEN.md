# Simplices all the way up?

[Chapter](README.md) · [Proof](HiddenSimplex.lean) · [Replay](MAP.md)

## Put two pairs somewhere

Label four independent axes A, B, C and D. A cancelling pair means one positive and one negative mark on the same axis. Give me four marks and tell me their net reading is zero. That leaves two pairs to place.

I can put both pairs on A, B, C or D. Those choices give the four corners. Or I can split the pairs between two axes. AB means one pair on A and one on B. Its full sum is exactly halfway between AA and BB.

![The ten allocations form four corners and six edge midpoints. The six midpoints enlarged on the right form a regular octahedron.](inside.svg)

The six split choices form a regular octahedron. AB and CD are opposite. AB and AC share A, so they are neighbors. These are exactly the six two-person subsets from the four-chair experiment. The labels have a different job here. They tell us where the pairs went.

The view looks through face AA–BB–CC toward DD. Dashed edges lie behind the front face in each drawing. The right panel enlarges the midpoint figure.

## Put seventeen marks somewhere

Suppose the net reading is one positive mark on A. Keep that one aside. Eight cancelling pairs remain. Freeze the number of pairs on D and inspect the other three axes.

![Nine triangular slices have 45, 36, 28, 21, 15, 10, 6, 3 and 1 possibilities, totaling 165.](slices.svg)

**At D = 0 the entire previous triangle is still there.** With the same original edge length, every distance on that face agrees with the three-axis experiment. Move one pair onto D and the next slice has 36 points. At D = 8 there is only the opposite corner.

The 165 possibilities need eight extra bits to distinguish them once the report is known. Seven bits give only 128 labels. Order is ignored and repetitions are allowed. The label recovers the counts. It carries no claim about sequence, identity or permission.

## The theorem

Start with $d \ge 1$ labeled axes and two signs on each. The **full** representation assigns each of the $2d$ signed marks a vertex $p_i^\pm$ in a real inner product space. Every two distinct vertices have the same distance $r>0$. We call the sum of those vertices, counting repetitions, $F$. The **report** keeps the batch size $N$ and each signed balance $z_i=x_i-y_i$, where $x_i,y_i$ count the plus and minus marks.

For a realizable report the number of hidden pairs is

$$
T=\frac{N-\sum_i |z_i|}{2}.
$$

The previous [bijection](Diagonal.lean) recovers the counts from the pair allocation $a$ by
$x_i=\max(z_i,0)+a_i$ and $y_i=\max(-z_i,0)+a_i$, where the $a_i$ are nonnegative integers summing to $T$. Write the resulting full sum as $F_z(a)$.

For **every** such equal-distance representation,

$$
\boxed{\|F_z(a)-F_z(b)\|^2 = r^2 \sum_i (a_i-b_i)^2.}
$$

The possible full sums form a finite lattice inside a regular simplex. If $T>0$, its $d$ corners are $F_z(Te_i)$, its affine dimension is $d-1$, and its side length is $rT\sqrt{2}$ for $d\ge2$. Each transfer of a single pair has length $r\sqrt{2}$. When $T=0$ only one point remains.

The count follows from the balances alone. Regularity in the full space uses the equal-distance assumption. If the reader keeps only a resultant vector along dependent directions, even the signed balances may be ambiguous.

| Axis pairs | Shape of the convex hull for positive T | Possibilities at T = 8 |
| ---: | --- | ---: |
| 1 | Point | 1 |
| 2 | Segment | 9 |
| 3 | Equilateral triangle | 45 |
| 4 | Regular tetrahedron | 165 |
| 5 | Regular 4-simplex | 495 |
| 6 | Regular 5-simplex | 1,287 |
| 17 | Regular 16-simplex | 735,471 |

## Where the dimensions go

Here is a concrete way to realize the theorem. In two copies of $\mathbb R^d$, send a signed mark to

$$
p_i^\pm=\frac r2 (e_i,\pm e_i).
$$

All distinct vertices are distance $r$ apart. One block records the axis totals $s_i=x_i+y_i$. The other records the signed balances $z_i$. At fixed batch size the totals have one constraint, $\sum_i s_i=N$. The original affine dimension splits as

$$
\underbrace{2d-1}_{\text{full simplex}}
=\underbrace{d}_{\text{signed balances}}+
\underbrace{(d-1)}_{\text{axis totals at fixed size}}.
$$

For single marks the signed block has vertices $\pm e_i$ after rescaling. Their convex hull is the $d$-dimensional cross-polytope. At fixed balance, the totals are $s_i=|z_i|+2a_i$. That is exactly where the missing simplex lives.

### Why the result survives a different drawing

For equidistant vertices $p_j$ and any real weights with $\sum_j w_j=0$, expansion gives

$$
-2\left\|\sum_j w_j p_j\right\|^2
=\sum_{j,k}w_jw_k\|p_j-p_k\|^2
=-r^2\sum_j w_j^2.
$$

Set the weights to the differences in multiplicities between two batches of the same size. On each axis, $\Delta x=(\Delta s+\Delta z)/2$ and $\Delta y=(\Delta s-\Delta z)/2$. Substitution gives the full distance law

$$
\|\Delta F\|^2=\frac{r^2}{4}\left(\|\Delta s\|^2+\|\Delta z\|^2\right).
$$

For a common report $\Delta z=0$ and $\Delta s=2(a-b)$. This proves the boxed formula. Distinct allocations stay distinct. For $T>0$ every point is the weighted average of the corners with weights $a_i/T$. The corners are equidistant, so their affine dimension is $d-1$.

At two pairs the split allocations are exactly the zero-one vectors with two ones. Their squared distances are $2r^2$ when the labels overlap in one axis and $4r^2$ when the labels are disjoint. Among four axes each split label has exactly one disjoint partner. The three complementary pairs give the three opposite directions of the octahedron.

## How much symmetry did we need?

[The pair-sum theorem](PAIR-SUMS.md) checks both directions. Equal positive distances between the pair sums alone characterize regularity for any positive pair count. The full split across different reports still uses the stronger hypothesis above.
