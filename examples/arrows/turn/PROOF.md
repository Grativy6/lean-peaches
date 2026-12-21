# Why turning alone cannot finish the six-plus-four design

[Drawing and explicit arrows](README.md) · [Source and checks](MAP.md)

This is a computer-assisted exclusion. All angles in the proof are specified by algebraic coordinates. The search uses no angular mesh or numerical tolerance. The original orientation uses a separate earlier computation. We will also prove a stronger extension statement for every other orientation.

## Setting

Let $\phi=(1+\sqrt5)/2$, $p=\phi-1$, $K=\mathbb Q(\phi)$, $W=K^3$, $L=1+p^2=3-\phi$. Take six vectors $F_i$ from the cyclic placements of $(0,1,\pm p)$. Define

$$
 H=\left\{\frac12\sum_{i=1}^6 \epsilon_i F_i : \epsilon_i\in\{-1,1\}\right\},\qquad
 I_0=\{\pm F_i:1\le i\le 6\}.
$$

After centering the first six, signs and permutations of these six generators do not change H. We allow all subset sums, even the empty one, for every exclusion. We ask for the five Platonic solids centered at zero, all with edge $2p$. The positions available are

$$
 H+\left\{\sum_{j=1}^4 m_j a_j:m\in\{0,1\}^4\right\},\qquad
 a_j\in\mathbb R^3,\quad \|a_j\|^2=L.
$$

This is the [previous experiment](../nine/TEN.md) scaled down uniformly by two. H already contains the required cube C and dodecahedron D. Let I, O and T stand for the icosahedron, octahedron and tetrahedron. I has vertex set $R I_0$ for an orthogonal map $R$, including all possible orientations. Calling a placement **aligned** means $R I_0=I_0$ as a set. Otherwise it is **turned**.

**Claim 1.** No such choice completes all five solids.

**Claim 2.** If the ten arrows already supply a turned I as above, appending any one arrow to those ten still cannot produce all five at a common center and a common edge length, even with new choices of center, edge, orientations and groups.

## The first loss of freedom

Write every point of W as a row of six rational numbers, first the three constant terms and then the three coefficients of $\phi$. The six $F_i$ have determinant of absolute value eight in these coordinates. They form a rational basis of W. The 64 points of H have squared lengths $3$, $6-3\phi$, $2+\phi$, $7-4\phi$ with multiplicities $20,20,12,12$. None has squared length $L$.

Let $r$ be the dimension of the rational span of all ten arrows. For two opposite I tips, write their sum as

$$
 0=h+h'+\sum_j(m_j+m'_j)a_j,\qquad h,h'\in H.
$$

Both tips must use a nonempty group of extra arrows. Since the coefficients are nonnegative and some are positive, this gives a nontrivial rational relation. Hence $r\le9$.

The rational six-spaces W and $RW$ are both contained in this span. Their intersection has rational dimension at least three and is K-linear. Thus its K-dimension is at least two. Take two K-independent vectors in the intersection and their preimages under $R$, also in W. In either frame K-independence implies real independence here, by a nonzero two-row minor. The cross product supplies the third basis vector in each frame. The image of that cross product is known up to sign. Hence $R$ is defined over K, and **every I tip belongs to W**. This proves rationality in the required field without restricting the orientation in advance.

If all the extra arrows lie in W, the three O radii would give a determinant of magnitude $(\sqrt2 p)^3$ in K. This is impossible since $\sqrt2\notin K$, as is seen by squaring $a+b\sqrt5$ for rational $a,b$. For Claim 2 in this case go straight to the last section with $E=K$.

## Two differences are enough

Now at least one extra arrow lies outside W. Consider the rational linear map $m\mapsto\sum m_j a_j$ modulo W. Its kernel has dimension at most three. A three-dimensional linear subspace of $\mathbb Q^4$ contains at most eight binary masks, by projection onto three independent coordinate positions. The zero mask cannot help. So **at most seven nonempty masks** can supply the twelve tips. A mask is useful here if its sum translates some point of H to a tip.

Assign one mask to each tip. If two use the same mask, their difference is a difference of points of H. Suppose all such differences were parallel. Then no mask could supply more than two tips, since a line meets the sphere in at most two places. At least five disjoint pairs would be necessary. But of the 72 distinct directed I differences, 60 are parallel to just four unordered tip pairs each and 12 to just one. These are exact cross-product counts in [frames.py](frames.py). Thus there are at least two nonparallel shared differences.

### Exact enumeration of placements

Use ordered pairs $u,v$ of nonparallel directed differences of $I_0$. Their images $a,b$ must be differences in $H-H$ with the same Gram matrix. Among all differences of H, 120 have an I chord length. Write $n=u\times v$, $k=n\cdot n$. The only two possibilities for the map are

$$
 R x=\frac{(x\cdot(v\times n))\,a+(x\cdot(n\times u))\,b
                  \ \pm(x\cdot n)(a\times b)}{k}.
$$

The source pairs are grouped by their Gram matrix and the sorted list of triples $(x\cdot u,x\cdot v,x\cdot n)$ for the twelve tips. Equal lists and equal Gram matrices give the same output sets for either sign, since these are coordinates against a basis. This gives 82 source types over 50 Gram matrices. All matching target pairs and both signs are used.

In [the enumeration](frames.py) field elements are pairs $a+b\phi$ and divisions are by integer norms after conjugation. Every output coordinate is checked to be an integer pair after scaling by 30. Divisibility is asserted, never used as a filter. Each output must pass the complete tip Gram table before identifying identical sets. The result is **52 distinct candidate sets**.

The 120 signed permutations of the six lines preserving their Gram matrix act by orthogonal symmetries preserving H. The program verifies that the following representatives have disjoint orbits covering all 52. They are vertical-axis turns with the indicated cosine and sine.

| Cosine | Sine | Orbit size | Fewest free shifts | Sizes in one minimum cover |
| --- | --- | ---: | ---: | --- |
| $1$ | $0$ | 1 | 2 | 6, 6 |
| $2/\sqrt5$ | $1/\sqrt5$ | 30 | 7 | 2, 2, 2, 2, 2, 1, 1 |
| $\sqrt5/3$ | $2/3$ | 10 | 4 | 3, 3, 3, 3 |
| $1/\sqrt5$ | $2/\sqrt5$ | 6 | 4 | 5, 5, 1, 1 |
| $0$ | $1$ | 5 | 3 | 4, 4, 4 |

The vertical-axis sweep in the drawing is a consequence of the full search. To check that no other stop in that quarter-turn occurs among the 52, inspect the possible images of $(p,0,1)$. Their first two coordinates divided by $p$ give the cosine and sine. Check signs, unit norm and all twelve images.

### A second coverage check

Count orthogonal maps with one **marked ordered pair of nonparallel directed differences** in the source whose two images are available differences of H. Use distinct difference vectors throughout, so two chords with identical displacement contribute one vector. For every Gram triple $g$, let $A_g$ count source pairs and $B_g$ target pairs. There are 4,920 source and 14,040 target pairs after restricting to the three chord lengths. Each matching pair of pairs permits exactly two orthogonal extensions. [tally.py](tally.py) gives

$$
 2\sum_g A_g B_g=1{,}108{,}800.
$$

Conversely use just the five proposed rotations. Form their orbits directly in physical coordinates by the signed permutations of the six lines, without calling the search. The 52 sets are distinct. Each is reached by at least 120 different maps by composing on the right with the verified symmetries of the source. Within each set count the ordered nonparallel pairs of difference vectors also in $H-H$. The [result](tally.log) is

$$
 120(1\cdot3360+30\cdot16+10\cdot96+6\cdot320+5\cdot504)
 =1{,}108{,}800.
$$

These already exhaust the first count. Any missing placement with at least one such pair would contribute something positive. The checks share the input coordinates and field arithmetic but count the maps in different ways.

## Which shifts can come from the same arrows?

For a fixed placement, list $z=y-h$ for every tip $y$ and every $h\in H$. Each distinct $z$ stores the set of tips it supplies. A recursion on the remaining tip set chooses its first missing tip and tries every shift covering it. This gives the minimum in the table without any restrictions on how to produce the shifts.

All five representatives pass two additional exact tests.

1. No listed shift has squared length L. Each useful mask has at least two members.
2. No two listed shifts add to a listed shift, even allowing repeats. The code checks a necessary condition for such an equality by taking all shift coordinates modulo the lattice generated by the six $F_i$. With coordinates scaled by 30 the adjugate of the F matrix gives residue classes modulo $30\cdot8$. No sum of two classes belongs to the class set.

There are eleven masks of size at least two. Useful masks have rational rank at most three, and no two may sum to another in the collection. [assignments.py](assignments.py) enumerates the subsets directly. Every five contain either such a sum or four independent masks. Every admissible triple is independent. Up to permuting the four arrow positions, 15 triples and six quadruples remain.

The aligned placement has already been tested, including the possibility of only two masks. [The previous proof](../nine/TEN.md) covers both opposite shifts and the other assignments. Both programs were [rerun here](unchanged.log). They rule out O and T together in that placement. For the four turned representatives the minimum cover size is at least three. Seven shifts are impossible, closing the 30-element orbit.

### Complete the assignments

Any successful covering contains an inclusion-minimal covering. Enumerate every such covering by three or four tip sets and every shift carrying each one. A set contributing no new tip can be skipped. The list is sorted by decreasing size, so a partial assignment can stop if even using the current size in every remaining slot would leave tips uncovered. All permutations of each chosen shift tuple are matched to all relevant mask representatives.

Three independent masks fix three vector sums in W. Add one coordinate row to make an invertible integer matrix. Check its adjugate identity exactly. The new row selects an actual arrow $t$ which must lie outside W, since otherwise all four arrows are in W. Check any fourth mask against the same assignment. Write the resulting arrows as

$$
 a_j=(m_j+u_jt)/d,\qquad m_j\in W,\quad u_j,d\in\mathbb Z,\quad d>0.
$$

In this formula $m_j$ is a vector, replacing the earlier mask-bit notation. Equal arrow lengths give four linear equations

$$
 2u_jm_j\cdot t=(d^2-u_j^2)L-\|m_j\|^2 .
$$

Identical parameterizations differing only in arrow order are tested once. Inconsistent systems are rejected. Rank three forces $t\in W$. All remaining systems have rank two.

| Orbit size | Covers of size 3 | Covers of size 4 | Assigned before deduplication | Inconsistent after deduplication | Rank 3 | Rank 2 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 0 | 4,096 | 1,536 | 1,024 | 0 | 0 |
| 6 | 0 | 16,384 | 4,608 | 3,032 | 0 | 40 |
| 5 | 64 | 13,824 | 5,760 | 3,472 | 288 | 144 |

The cover counts include the choices of the actual shifts. Counts describe one representative of each orbit. They do not count inequivalent physical designs.


## What field do the real solutions need?

For two independent rows $u\cdot t=x$, $v\cdot t=y$, put $n=u\times v$. The solution of smallest norm is in W and its squared length is $\|xv-yu\|^2/\|n\|^2$. Imposing $\|t\|^2=L$ thus gives

$$
 \Delta=L\|n\|^2-\|xv-yu\|^2,\qquad
 t=t_0\ \pm\ \frac{\sqrt\Delta}{\|n\|^2}n.
$$

The sign and square tests are exact. Nonnegative squares in K place $t$ in W, already covered. To test $a+b\phi$ for integral $a,b$, its norm $a^2+ab-b^2$ must be a nonnegative integer square. Try both signs $q$ of its square root. A root $(m+n\sqrt5)/2$ would require $m^2=2a+b+2q$ and $5n^2=2a+b-2q$. Both $m$ and $n$ must be integers because a reduced rational denominator squared cannot properly divide 1 or 5 respectively. Check both squares and $|mn|=|b|$. Signs of $m,n$ can be chosen accordingly.

| Orbit | Rank two | Negative $\Delta$ | Square in K | Real solutions outside W, counted by parameterization |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 40 | 20 | 0 | 20 |
| 5 | 144 | 24 | 24 | 96 |

For every one of these 116 descriptions [replay.py](replay.py) verifies that $2\Delta$ is **not** a square in K. The coordinate field $E=K(\sqrt\Delta)$ therefore does not contain $\sqrt2$. Indeed if $(a+b\sqrt\Delta)^2=2$ with $a,b\in K$, the mixed coefficient forces $ab=0$. The case $b=0$ is impossible in K. Otherwise $(b\Delta)^2=2\Delta$.

The same field conclusion holds after undoing the symmetry reduction. Every symmetry used sends a real basis selected from the six $F_i$ to vectors in W, so its entries are in K. Thus **whenever these ten arrows supply a turned I, their coordinates lie in some real field containing K and omitting $\sqrt2$**. This includes the earlier case $E=K$. The determinant test already excludes O at the prescribed edge. This finishes Claim 1.

### Another check on the actual points

In the rank-two cases with $t\notin W$, any new K-linear equation on $t$ must be a consequence of the two independent equations, or else it is inconsistent or forces $t\in W$. This is an exact test by elimination. A norm constraint for $(m+u t)/d$ is such an equation because the squared length of t is known. Equality of two such vectors means equality of both coefficient parts.

The replay enumerates all 1,024 groups in each of those parameterizations. No position has squared radius $3p^2/2$ for T. In the 20 cases of the six-element orbit there are no opposite pairs on the O sphere of squared radius $2p^2$. In the 96 quarter-turn cases the eligible opposite pairs give exactly the lines through

$$
 (0,p,\pm p),\qquad (p,\pm p,0),\qquad (\pm p,0,p)
$$

in the chosen frame. Each line is perpendicular only to its partner in the same displayed pair. Half-sums and half-differences of perpendicular representatives recover the three coordinate half-edges of the original cube. The six lines are the cube's twelve edge midpoints in opposite pairs. [The explicit example](README.md) realizes this arrangement.

## One more arrow

Here is a general obstruction, independent of the enumeration once its field hypothesis is supplied.

**Lemma.** Let E be a real subfield containing $\sqrt5$ and omitting $\sqrt2$. For any vector $g\in\mathbb R^3$, the union $E^3\cup(g+E^3)$ cannot contain a regular dodecahedron, cube and octahedron sharing a center and a positive edge length.

If $g\in E^3$, go directly to the volume calculation below. Otherwise reduce points modulo $E^3$, an E-linear subspace of $\mathbb R^3$. The only available classes are $0$ and $[g]\ne0$. Label these classes zero and one. The sum of the two labels in every opposite pair is the same, because every pair sums to twice the common center. It is 0, 1 or 2.

Suppose the sum is 1. Centered radii then have classes $\pm[g]/2$. Apply an E-linear functional on the span of the needed classes taking $[g]/2$ to 1. The radii all read $\pm1$. This scalar reading is available over E, so it respects multiplication by $p$ and $\phi$.

The D radii are a real linear image of the standard cube corners and three rectangles. Write $x,y,z$ for the readings of the images of the three standard basis vectors. These lie in the scope of the functional since the basis vectors are half-differences of cube corners. The four expressions $x\pm y\pm z$ all square to 1. Subtract the equations to get $xy=xz=yz=0$. At most one coordinate reading is nonzero. One of $px+\phi y$, $py+\phi z$, $pz+\phi x$ is therefore zero, impossible for a D corner. This is [Turned.no_two_levels](Turned.lean).

So the sum is 0 or 2. All the vertices of these three solids lie in one translate of $E^3$. All their differences and centered radii are in $E^3$. Write $q$ for the common edge squared, $X$ for the determinant of three cube edges meeting at a vertex, and $Y$ for the determinant of three perpendicular O radii. Orthogonality gives

$$
 X^2=q^3,\qquad Y^2=(q/2)^3,\qquad (X/(2Y))^2=2 .
$$

Since $X,Y\in E$ and $Y\ne0$, this contradicts the field hypothesis. The last identities are in [Turned.lean](Turned.lean).

The subset sums of the original ten arrows are in $E^3$. Adding an **arbitrary** arrow g gives a subset of exactly the union in the lemma. The argument allows a new center, a new positive scale, new orientations and new choices of groups. This proves Claim 2. It does not require that a new drawing reuse the originally turned I.

## The second working turn

Besides the quarter-turn in [the illustrated example](README.md), take $\tan\theta=2$ in the first quadrant. Put

$$
 X=\frac15(\phi-3,4-3\phi,0),\qquad Y=(2-\phi,-1,0),\qquad
 t=\frac14(1,5\phi-10,\sqrt{59\phi-78}).
$$

Choose $a=-X-Y$, $b=t$, $c=X-Y+t$, $d=Y-t$. Each has squared length L. The shifts $c+d=X$, $b+d=Y$, $a+c+d=-Y$, $a+b+d=-X$ supply five, one, one and five tips. [witness.py](witness.py) checks the lengths, the two regular pentagons in parallel planes and their two opposite poles, as well as the exact underlying groups for the drawing. The four extras differ from those in the quarter-turn example.

## Unresolved

The first six directions and the original midpoint are hypotheses of the search. The lemma about adding one arrow applies after those ten already give a genuinely turned I. A different six-direction starting pattern, or an eleventh arrow involved from the beginning, is outside this result.
