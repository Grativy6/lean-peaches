# Why seven equal arrows fail in three dimensions

[Constructions and statement](README.md) · [Replay map](../MAP.md)

This is a computer-assisted exclusion. Its continuous reductions are explained here. The finite checks use integer and rational arithmetic. The Lean construction checks are separate.

It suffices to rule out a **dodecahedron, icosahedron and octahedron** together. We allow one shape to use any subset of sums, allow unrelated centers and orientations and even allow the empty word. This relaxes the problem for the lower bound. Reversing an arrow and complementing its bit translates all the sums by the same vector. Permuting arrows merely relabels them.

## 1. The dodecahedron constrains every design

Let $K=\mathbb Q(\phi)$ with $\phi^2=\phi+1$. Center, rotate and uniformly scale coordinates so the dodecahedron has the eight corners $(\pm1,\pm1,\pm1)$ and all signed cyclic rotations of $(0,\phi-1,\phi)$. We use differences throughout. The translation has no effect.

The rational span of vertex differences is $K^3$. Flipping one sign supplies $2e_i$ or $2\phi e_i$ for every axis. These are six rationally independent directions. Thus six chairs are necessary even to draw this one solid. A six-chair solution could be enlarged to seven by leaving an extra equal arrow unused. We need only exclude seven.

Choose one binary word for each vertex, even when several work. Complement columns so a distinguished vertex has the all-zero word. Write X for the other 19 rows of seven bits. Write D for the 19 vertex differences in six rational coordinates, ordered as the three coefficients of 1 and then the three coefficients of $\phi$.

Any rational combination of rows killing X also kills the geometric differences. Irrationality of $\phi$ separates the six coefficients, so the combination kills D as well. By linear algebra the rational column space of D lies inside that of X. The rank of X is either six or seven. We treat both. Rank here refers to the chosen vertex words, not to the real dimension of space.

## 2. Rank seven fixes all the arrows

This is the case where the chosen words carry one extra independent column beyond the dodecahedron coordinates.

[columns.py](columns.py) takes six independent rows of D as anchors. For each of the $2^{19}$ possible binary columns, interpolate its six anchor entries as a linear function of the rational coordinates and subtract this prediction on the other thirteen rows. Clearing a common denominator gives an integer residual. The residual map has kernel exactly the column space of D.

All seven columns have proportional residuals because there is just one extra dimension. Group nonzero residuals by their primitive signed direction. Thirteen columns have residual zero, including the excluded all-zero column. At least two selected columns must have nonzero residual. With just one, applying the residual map to the geometric equation forces that arrow to vanish. A zero arrow is impossible since the common length is positive.

There are 60,556 direction classes with at least two members. The program enumerates dot-product-preserving permutations of the twenty vertices. Each acts by permuting the bit entries and complementing when needed to restore the zero reference. For every reduction the program checks equality of the entire transformed class and invariance of the twelve eligible zero-residual columns. This leaves 618 representatives. Even a subgroup would suffice if every omitted class has such a witness.

For each representative, use the six anchors and a seventh row witnessing a nonzero residual. This restriction is injective on the entire seven-dimensional column space. Iterate all seven-column selections with at least two nonzero residuals. A nonsingular restriction uniquely determines the arrows by solving seven linear equations in each of the six rational coordinates.

| Test | Remaining selections |
| --- | ---: |
| Chosen after symmetry reduction | 3,876,699 |
| Nonsingular | 1,536,606 |
| Seven equal nonzero squared lengths | 28,492 |
| After signs, order and a common rational factor | 844 |

[columns.cpp](columns.cpp) uses fraction-free elimination. For each survivor it explicitly checks the original seven equations after multiplying by the common denominator. [modular.cpp](modular.cpp) uses a different elimination with back substitution modulo 65,537. That modulus exceeds every possible absolute determinant. Bordering a 7 by 7 binary matrix by a leading row and column of ones and replacing each old entry x by $1-2x$ gives a sign matrix whose determinant has magnitude $2^7$ times the original. Hadamard’s bound gives $8^4/2^7=32$. The residue check is a cross-check. The exact test makes the decision.

For each fixed list, enumerate all distinct subset sums. Group every unordered pair of different points by **endpoint sum and squared separation**. A regular octahedron requires, in a single group, three pairwise perpendicular endpoint differences. [fixed.py](fixed.py) finds none in these candidates. This test allows arbitrary centers and coincident representations.

## 3. Rank six leaves one movable arrow

All columns now interpolate exactly on the dodecahedron. In centered coordinates turn a bit into its sign, twice the bit minus one. Any nonconstant affine sign function takes opposite values on opposite vertices. In fact the mean of opposite signs is the same constant for every pair, and a mean of ±1 forces a constant column.

Write $f$ for a nonconstant linear sign row with $x_i=f(e_i)$ and $y_i=f(\phi e_i)$. On the cube corners, flipping one coordinate shows $x_i\in\{-1,0,1\}$. Aligning signs shows $\sum |x_i|=1$. Up to overall reversal x is one of the three unit coordinate vectors. On the other twelve vertices, each $y_i-x_i$ and $y_{i+1}$ have sum and difference in $\{-1,1\}$. Exactly one is zero, and the other is ±1. Testing the resulting 81 choices leaves twelve possible sign rows.

Choose any six independent rows. In the signed convention each column is a half-arrow, because bit = (sign + 1)/2. This changes all lengths by a common factor. Let $m_i$ be the six columns of the inverse of the chosen row matrix. The implementation multiplies them all by four to clear denominators and verifies the inverse by multiplication. There are 494 independent bases among the 924 choices.

### Seven distinct sign rows

For a seventh sign row $f=\sum_i\lambda_i f_i$, write its vector as t. The other vectors are forced to be $m_i-\lambda_i t$. With $R=|t|^2$ the equal-length condition gives six equations **linear** in the three coordinates of t and R,

$$
2\lambda_i m_i\cdot t+(1-\lambda_i^2)R=|m_i|^2.
$$

[models.py](models.py) checks all 792 choices. Of these, 120 lack rank six and 360 give inconsistent equations. In all other 312 the unique linear solution violates $R=|t|^2$. The program would stop on an underdetermined consistent system. No such case occurred.

### One constant row or one repeated row

These are the only remaining possibilities. In the first, append a free t to the six columns. In the second, replace one column h by t and $h-t$. The untouched columns must have a common positive squared length R. Require $|t|^2=R$ and in the split case $2t\cdot h=|h|^2$.

There are 486 eligible base and role choices. Matching exact Gram matrices by signed permutations, with the split position marked when applicable, reduces these to 18 cases. A matching Gram matrix gives a real orthogonal change of coordinates. Sign reversal of a marked column reverses the whole split. Each reduction has an explicit equality test in [models.py](models.py).

## 4. Protect against different codes for the same midpoint

If two different sums of two binary words have the same geometric value, subtract them. There is a relation on the seven arrows with coefficients from −2 through 2. The coefficient of t after substitution cannot vanish in a nontrivial relation. Otherwise the original six independent columns force every coefficient to be zero.

Enumerate these relations. In the split case the contribution from the two pieces is $a h+(b-a)t$ for $a,b\in\{-2,-1,0,1,2\}$. Negate the relation to make $b-a>0$. In the extra case take $a=0$. Every relation determines t, so the search is finite. The exact squared-length tests leave 297 normalized lists. The same direct midpoint enumeration rejects all of them. It also rejects the six-column bases used below. The union of all fixed lists examined, including rank seven and duplicates removed, has size 1,096.

This step matters. Assuming unique opposite words at the start would omit potential arrangements.

## 5. The remaining motion can be eliminated algebraically

Every geometric midpoint now has a unique **coordinatewise word sum**. Two decompositions can still differ. For three pairs about one center, the coordinates whose sum is one are exactly the bits that change across each pair. Thus all three axis differences have the same support, with independent signs. Any common factor of two in the choice of radius or diameter is harmless.

If t cancels on all three axes, their differences are those of an octahedron in the tested six-column list. To see this, in the extra case the extra bit is fixed. In the split case either both bits are fixed or both change in the same direction within each pair. Merge them into the original bit. The common support gives a common midpoint in that six-bit box.

Otherwise, write the three axis vectors as
$$
p+a t,\quad q+b t,\quad r+c t, \qquad a>0,\ b,c\ge 0.
$$

Reverse each axis as needed and reorder. The vectors p, q and r consist of signed sums over the same active subset of untouched columns, with these possibilities for the remaining terms.

- One extra active bit gives coefficient 1 on each axis. This also covers just one active member of a split by exchanging the names of its pieces.
- With both split members active, opposite signs give $2t-h$ after orientation. Matching signs give h after orientation. Each axis independently chooses one case.

[support.py](support.py) enumerates all such triples, ruling out repetitions of the same oriented vector that would preclude perpendicularity. There are 1,341,032 candidates across the 18 representatives. We never sample the angle of t.

Suppose the axes are orthogonal with equal squared length $z>0$. Set
$$
U=aq-bp,\quad V=ar-cp,\quad d=a^2+b^2+c^2,\quad Y=ap+bq+cr.
$$
These expressions eliminate t from the differences. The necessary identities
$$
U^2=(a^2+b^2)z,\qquad V^2=(a^2+c^2)z,\qquad U\cdot V=bc z
$$
fix z and leave 14,976 triples. Here a vector squared denotes its squared norm.

Put $N=U\times V$. The vector $Y+dt$ is perpendicular to both U and V, and has squared length $dz$. Since $N^2=a^2dz^2$, in **three dimensions** this forces
$$
Y+dt=\pm N/(a\sqrt z).
$$
Consequently $|t|^2=R$ implies
$$
a^2 z\,(Y^2+dz-d^2R)^2=4(N\cdot Y)^2 .
$$
This leaves 408 triples. In the split case $2t\cdot h=h^2$ also implies
$$
a^2z\,(2Y\cdot h+d h^2)^2=4(N\cdot h)^2.
$$
There are 58 survivors. These are necessary tests. Squaring can keep extra candidates, which is safe for an exclusion.

## 6. The last 58 lose the icosahedron

For every survivor the exact value z is **not a square in K**. For $z=x+y\phi$, if $z=\alpha^2$ in K, then its norm $x^2+xy-y^2$ is a rational square. For one choice of its signed square root n, both $2x+y+2n$ and $(2x+y-2n)/5$ must be rational squares. These are the squares of the sum of the conjugates of $\alpha$ and of their difference divided by $\sqrt5$. The code uses integer square roots on the numerators and denominators and rejects both signs.

If t belonged to $K^3$, the matrix of the three axes would be over K. Its determinant squared would be $z^3$, making $z=(\det/z)^2$ a square in K. Hence **t lies outside $K^3$**.

The rational span of the dodecahedron differences is $K^3$, of rational dimension six. The differences of any regular icosahedron also span a rational space of dimension six stable under multiplication by $\phi$. In standard coordinates this follows by flipping signs in cyclic rotations of $(0,\pm1,\pm\phi)$. Arbitrary rotations and uniform scalings preserve the property.

Both spaces would lie in the rational span of seven arrows, so their intersection has rational dimension at least five. The intersection is itself stable under multiplication by $\phi$. It is therefore a K-vector space and has even rational dimension. The two six-dimensional spaces must coincide.

Every icosahedron vertex difference would consequently cancel the coefficient of t. For the extra arrow this fixes its bit. For a split it fixes the difference of the two bits, leaving a translation and the contribution of one ordinary h bit. Either way, an icosahedron would have to occur already in the original six-column subset sums up to translation.

Its six antipodal axes must use all six bits. The support is common by rational independence and fewer than six directions cannot span the differences. Distinct axes of a regular icosahedron have squared cosine $1/5$, as seen directly from the standard coordinates. Each possible axis must therefore have at least five equal-length partners satisfying $5(u\cdot v)^2=(u\cdot u)^2$. For the bases associated with all 58 survivors, no signed sum among the 32 directions up to sign has five such partners. This is the final exclusion.

## Scope

The claim depends on the written reduction and executable enumeration together. It is a result about exact Euclidean shapes under one fixed set of binary sums. The argument does not impose a common center. Its three-dimensional cross-product step explains why extending the construction to a fourth dimension is meaningful.
