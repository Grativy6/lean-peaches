# Could the icosahedron leave the original coordinate field?

[Main proof](PROOF.md) · [Binary rows](outside.py) · [Metric test](metric.py) · [Output](other.log)

Use K, W, F, H, M and L from the main proof. Suppose the rational rank is ten and the icosahedron has orientation R. Modulo W, the extra five vectors span four rational dimensions. Their five coefficient positions therefore have just one rational relation up to scaling.

## The relation

If I were in W, its masks could span at most one dimension. All twelve vertices would have to use one shift. Its centroid would then be in W, but more directly a single shift cannot supply all the vertices. If it did, all its chords would occur among differences of H, so it would appear in the earlier 52-placement check and cost at least two shifts. Thus $RW\ne W$. The rational intersection of W and $RW$ has dimension at least two. It is K-linear, so its dimension is exactly two over the rationals, since a larger intersection would force equality by cross products. Hence $W+RW$ is the entire ten-dimensional rational span.

Take the primitive nonnegative relation h supplied by the two masks of an antipodal pair of I. Its entries are at most two. Each antipodal pair sum is a positive integer multiple of h. All five positions must be in its support. Otherwise the chosen I masks could span at most three dimensions modulo the relation. There must be at least four positions with coefficient one, since positions of weight two are fixed in every pair summing to h. More explicitly, when some entry is two the centered differences of the masks use only the weight-one positions. Up to permutation this leaves

$$
 h=(1,1,1,1,1)\quad\text{or}\quad h=(1,1,1,1,2).
$$

When h is all ones, some mask pair must sum to h rather than twice h since the projected rank is four. Thus the sum of the five extra arrows belongs to $\Lambda$. A pair summing to twice h would place both I vertices in $H+\Lambda$, impossible by the mean squared norm. In particular each pair sums to h.

Use the quotient coordinates $q_i(m)=h_5m_i-m_5$ for $1\le i\le4$. The kernel is precisely the rational line through h. For h all ones a projected column is binary up to overall sign. For the doubled type $m_5=1$ on I and the four entries are signs. No I column can be zero, since the only masks of class zero are empty or, in the first case, full. These put a tip in $H+\Lambda$. Such a class also cannot supply O, since its mean squared norm is 1. It cannot supply T, since its mean squared norm is $3/4$.

## Why a small set of matrices suffices

Let B be the four-by-six array of projected I columns in the order of the six F representatives. Its kernel corresponds exactly to the K-line of input vectors whose rotated images lie in W. It is invariant under M, so its Euclidean orthogonal complement, the row space of B, is also invariant.

Choose two rows $u,v$ forming a basis over K in that four-dimensional rational space. Then $u,v,uM,vM$ span it over the rationals. [outside.py](outside.py) enumerates all pairs of possible rows, with one common choice of column signs for the first type. Overall reversal lets the first sign be fixed. A four-by-four integral Gram determinant verifies independence. For every nonzero determinant a proposed inverse times the determinant is checked by exact multiplication. Form the complete list of allowed rows in each such space, take independent fours and reduce by the signed diagram symmetries of F and allowed arrow permutations. For the first type, changing the reference position amounts to adjoining a zero row, subtracting the designated reference and dropping it. No independent reversal of a single arrow is used.

For that first type, if $By=0$ for an integer y, the corresponding combination of I tips belongs to $\Lambda+(\sum y_i)H_0$ for any fixed $H_0\in H$. Thus $\sum y_i$ is even. Let g be the gcd of four-row maximal minors of B. The signed cofactors on any five columns divided by g form an integer null vector, so the sum of its entries must be even. This explains the augmented determinant test with an extra row of ones. The enumeration leaves 796 and 246 representatives.

## The part that changes sign

Take $u\ne0$ on the input K-line, $d=u\cdot u$. A K-orthogonal matrix takes u to $Ru$, using a reflection in the perpendicular bisector if needed. After this change of frame and a possible reflection over K fixing u, the remaining rotation fixes u and acts in its perpendicular plane as $c\,\mathrm{Id}+s(u\times\cdot)$ with $c^2+d s^2=1$.

Every O radius is a sum of a vector in W and a rotated vector from W. Its Gram requirements are linear in c and s, since products of two rotated vectors are unchanged. At least one condition is nonconstant, or we could use $c=1,s=0$, putting O inside W. Intersecting the resulting line with the ellipse shows that all coordinates lie in an extension of K of degree at most two. By the O determinant this is exactly $K(\sqrt2)$.

Let the **odd part** of a point be half its difference from the image under $\sqrt2\mapsto-\sqrt2$. Write $c=c_0+\sqrt2 c_1$, $s=s_0+\sqrt2 s_1$. The odd part of R is zero on u and a scaled isometry of squared scale $\tau=2(c_1^2+d s_1^2)$ on the perpendicular plane. We have $c_0c_1+d s_0s_1=0$. Consequently $d(1-\tau)/(2\tau)$ is a square in K. These statements also give $0<\tau\le1$ under both real embeddings of K.

For O form the matrix of the three perpendicular radii. For T take the three pair sums of one tip with the others. Both matrices have Gram matrix $2p^2\mathrm{Id}$. The conjugate of either matrix has opposite determinant. Its relative transformation is an orthogonal map of determinant $-1$. Their difference has rank at most two because all odd parts are in the same plane. An improper orthogonal map in three dimensions with a fixed direction is a plane reflection. Thus the columns' odd parts lie on one line for each solid, and their total squared length is $2p^2$. For T the same conclusion holds for its four tips, obtained from those three columns by the four half-sign combinations. Indeed the three rows of that sign table, divided by two, are orthonormal. The lines for O and T need not agree.

## The exact tests

For a quotient label x take the rational representative $B^\top(BB^\top)^{-1}x$ in F coordinates. This is perpendicular to the input K-line also in physical space, because the F Gram matrix is $L\,\mathrm{Id}+pM$ and preserves both spaces. The Gram form for projected points before scaling by $\tau$ is

$$
 G=(BB^\top)^{-1} B (L\,\mathrm{Id}+pM) B^\top(BB^\top)^{-1}.
$$

[metric.py](metric.py) clears the common denominator $\det(BB^\top)^2$. Try all collinear triples of nonzero projected O labels allowing repetitions, with the negatives present. Their G total fixes $\tau$. Require the square condition above and both real embeddings of the bounds on $\tau$ and on every arrow's odd squared length, which cannot exceed L. Enumerate all collinear quadruples of T labels with zero sum and the same total.

The doubled type has no remaining possibility. In each of the twelve remaining tests of the first type, the maximal minors of B have gcd one and the projected T tips are two equal pairs of opposite labels.

Two equal nonzero labels here mean the very same mask. Thus two T tips differ by a short chord in $H-H$. Its length is $2p$. By a signed symmetry of H that chord may be taken to a coordinate vector of length $2p$. The two T tips have opposite odd parts paired with the other two tips. Their even components within the equal-label pair are opposite, since their pair sum has squared length $2p^2$ and its odd part already has that squared length. Indeed each odd part has squared length $p^2/2$. Hence each even component is half the short chord and belongs to $\mathbb Z[\phi]^3$ in this frame.

Since the maximal minors have gcd one, every integral projected mask is an integer combination of the six projected I columns. This follows by combining the adjugates of four-column minors with Bézout coefficients. Subtract that combination of actual I tips from a T point. The remaining vector belongs to $\mathbb Z[\phi]^3$, since the residual extra mask is an integer multiple of h and H has integral entries. Thus the I combination has integral even part. Its squared length belongs to $\mathbb Z[\phi]$ by the I Gram matrix. Its odd part is unchanged from the T point, is perpendicular to its even part, and has squared length $p^2/2$, which is not integral. Contradiction.

This disposes of the one rank in which I could have left W. The [main proof](PROOF.md) handles all the remaining ranks.
