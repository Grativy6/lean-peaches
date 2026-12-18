# Why eight equal arrows fail at a common center

[The question and construction](README.md) · [Run the proof](../MAP.md)

This is a computer-assisted lower bound. We spell out the reductions to finite checks, including the cases with continuous freedom. We need only three solids. In the proof D denotes the dodecahedron, I the icosahedron and O the octahedron. We permit different radii and orientations.

## 1. Translation and the rational coordinates

For eight arrows $a_i$, subtract half their total from all points and write $v_i=a_i/2$. The available points in this frame are exactly

$$
Vb=\sum_{i=1}^8 b_i v_i,\quad b_i\in\{-1,1\}.
$$

We allow all sign words even if one arose from the empty group. The common center c is still unknown. Flipping a column sign, permuting columns or applying one similarity to the whole diagram preserves the question. We use neither injectivity of V over the rationals nor unique histories.

Rotate, reflect and uniformly scale the entire picture so the ten pairs of D relative to c are $\pm d_j$, where the representatives in order are

$$
\begin{array}{llll}
(1,1,1),&(1,1,-1),&(1,-1,1),&(1,-1,-1),\\
(0,-p,\phi),&(0,-p,-\phi),&(\phi,0,-p),&(-\phi,0,-p),\\
(-p,\phi,0),&(-p,-\phi,0),
\end{array}
$$

where $p=\phi-1$. These are the standard cube and rectangles of a dodecahedron, with one choice of coordinate order. Use $K=\mathbb Q(\phi)$ and represent $(x,y,z)+\phi(u,v,w)$ by its six rational coefficients. The irrationals separate exactly. The rational span of the vertex differences is $K^3$ because flipping rectangle or cube signs supplies $2\phi e_i$ and $2e_i$ on every axis. Hence the rational rank of V is at least six and its rational kernel has dimension at most two.

For O three radii must be nonzero, mutually perpendicular and of equal length. For I six radii must have the same positive length and for every pair of distinct radii x and y representing different opposite pairs,

$$
5(x\cdot y)^2=(x\cdot x)^2.
$$

This follows from the signed cyclic rotations of $(0,1,\phi)$. These tests are necessary. They are used only to exclude candidates. A filter may keep extra candidates.

## 2. Why there are only three kinds of center

For the full set of possible midpoints over c let

$$
E=\{e\in\{-1,0,1\}^8:Ve=c\}.
$$

If $Vb,Vb'$ have midpoint c then $e=(b+b')/2$ lies in E. Their centered radius has the form $Vs$, where $s=(b-b')/2$. Exactly the zero coordinates of e carry signs in s. Conversely any signs in precisely those positions give such a pair. Thus E captures every possible encoding, including collisions.

The affine dimension of E is at most two because its differences are in the rational kernel. If $c=0$ we can always use complementary words for opposite points, so all required radii are full signed sums. This gives the **full-sign case** in section 4.

Suppose $c\ne0$. A coordinate constantly +1 or constantly −1 throughout E is unused in all radii. Remove it, translating the center. We can discard all such coordinates. If only one pattern remains, all the radii are full signed sums on at most seven arrows. A line containing at least three ternary points has exactly three, evenly spaced. Each varying coordinate is then zero at the middle point. After deleting the constant nonzero coordinates the middle point is the zero vector. Again we have a full-sign case on at most seven arrows.

The remaining possibilities are two distinct midpoint patterns, or an affine plane of midpoint patterns. The former reduces to one of the small cases below. The latter is treated independently in section 6. With two independent kernel differences there cannot be a constant nonzero coordinate, since deleting it would leave at most seven columns of rank at least six with two independent kernel relations.

## 3. Exactly two midpoint patterns

By changing column signs, write the two patterns as

| Block | U | X | Y | Z |
| --- | --- | --- | --- | --- |
| First pattern | 0 | +1 | 0 | +1 |
| Second pattern | 0 | 0 | +1 | −1 |

Capital letters denote blocks, and $\Sigma X$ denotes the sum of their vectors. Then $\Sigma X-\Sigma Y=-2\Sigma Z$. The centered radii are contained in the union of full signed sums on $U\cup X$ and on $U\cup Y$. In particular the active column count $|U|+|X|+|Y|$ is at least six, so $|Z|\le2$.

**When X and Y are both present**, write the signed coefficients on these blocks as $s_i,t_j$, with one block entirely zero and the other consisting of signs. Choose distinguished members $x_1,y_1$ of the two blocks. Use the following new signs, keeping all U signs.

- $s_i+t_1$ for $i>1$, on the old arrows $x_i$.
- $t_j+s_1$ for $j>1$, on the old arrows $y_j$.
- $s_1+t_1$ on $H=(x_1+y_1-\sum_{i>1}x_i-\sum_{j>1}y_j)/2$.
- $s_1-t_1$ on $J=(\Sigma X-\Sigma Y)/2=-\Sigma Z$.

Expansion gives exactly the same vector. We may now allow these signs to vary independently. If Z is empty, J vanishes and can be omitted. If Z has one member, J has the common length. Both cases give at most seven signed arrows with at most one exceptional length. If Z has two members there are at most six signed arrows of arbitrary length. Zero effective arrows can be discarded.

**When one block is empty**, take it to be X. If Z is also empty there is a full-sign midpoint. Otherwise written radii use all the U positions, and either every Y position or none of them. There are six or seven active equal arrows. When there are seven, Z has exactly one member and $|Y|\ge2$, since one unit vector cannot equal twice another. There must be a nonzero active Y contribution in some chosen D word if U has fewer than six seats. This gives the **block-omission case** tested below. We relax the additional constraint on the sum of Y for the exclusion.

## 4. Exhausting the sign tables

Write $D_0$ for the ten-by-six rational coefficient matrix of the displayed representatives. Choose one word for each of those representatives and put them into a matrix S with ten rows and at most eight columns. If $S B$ is the physical dodecahedron, every rational relation among the rows of S kills the corresponding rows of $D_0$. Therefore the column space of S contains the six-dimensional column space of $D_0$. Its rank r is 6, 7 or 8.

### Enumeration

[options.py](check/options.py) uses the residual operator $W=20(I-D_0(D_0^TD_0)^{-1}D_0^T)$. The program verifies the exact integer identities $W^2=20W$, $W D_0=0$, symmetry, trace 80 and both required ranks. Four independent rows of W suffice to distinguish residuals. Their kernel is the column space of $D_0$.

Up to reversing a column, there are 512 full sign columns. Exactly twelve have zero residual. The others give 135 rational lines, and pairs of nonproportional residuals determine 4,040 planes. Residual dimension is $r-6$. We must select all columns from one such plane, one line, or the zero class, respectively. The program reduces lines and planes by actual dot-product-preserving symmetries of D. It checks each orbit against the lists of residuals. There are 84 plane representatives and six line representatives.

For block omissions, the set of dodecahedron rows on which Y is present specifies its support. If this is a proper, nonempty subset of the ten rows, enumerate its images under the same symmetry group. For each support add all columns that carry signs there and zeros elsewhere, up to reversal. The seven-column, rank-seven restriction needs at least two of those columns. Six-column restrictions and lower ranks use the zero-residual class where applicable. When Y is present in every D row we try every possible omitted block later. No assumption is made that I or O always uses Y.

### Tests by rank

- **Eight columns, rank eight.** The columns must be different up to reversal. Choose eight independent row positions of the whole residual-plane family. Restriction to them is injective on that eight-dimensional space. [sieve.cpp](check/sieve.cpp) eliminates the first six unknowns. Cramer’s rule on the remaining pair gives a fast necessary equal-length test. The program back-substitutes before retaining an assignment. [fixed.cpp](check/fixed.cpp) reconstructs the exact rational coefficients, verifies the equations, and groups all signed rays up to reversal by squared length. It tests for the two required cliques, three perpendicular rays for O and six mutually equiangular lines for I. Among 1,830 lists 24 passed O and 52 passed I. None passed both.
- **Eight columns, rank seven.** Choose a basis of seven from a residual line. The eighth may repeat a column. The loop in [motion7.cpp](check/motion7.cpp) chooses the column to omit by the last nonzero coefficient in the unique dependence, so every multiset occurs. Subtracting a scalar multiple of one free vector from each basis solution gives all realizations. Four linear constraints of full rank on its three coordinates and squared length already suffice to test consistency and its squared norm. Lower ranks are retained unless two fixed lengths already differ. The remaining candidates go to the one-vector test.
- **Eight columns, rank six.** Take every multiset of eight from the twelve zero-residual rows up to symmetry, retaining its 315 full-rank representatives. Two free vectors remain. The two-vector test below leaves only 744 proposed octahedron triples to check over K. Exact elimination rejects all of them even before needing further conditions on I.
- **Seven signed columns, at least six equal.** Rank seven fixes the solution. [reduced.cpp](check/reduced.cpp) considers every independent seven-column selection on the six line representatives. One of the first two columns must have the repeated length. Rank six uses all zero-residual sets of seven distinct columns, plus every possible split of one of six independent columns into two with the same sign pattern. Each possible exceptional length is allowed in turn.
- **Six signed columns.** Six independent columns are necessary. The driver checks all 494 bases and directly excludes O in their signed sums with unrestricted lengths.
- **Six or seven active equal columns with block omissions.** At rank seven the restricted columns are independent. At rank six there can be at most one repeated column. [systems.py](check/systems.py) tries the support choices above and records precisely which positions can be jointly omitted. The tested set includes full signed sums as well.

Whenever a matrix is inverted on selected rows we require their independence. For the integer sign matrix of order eight the determinant is a multiple of 128 by row subtraction and is at most $8^4=4096$ by Hadamard’s bound. Thus a nonzero determinant survives modulo 1009. The order-seven matrices have entries $0,\pm1$ and determinant at most $7^{7/2}<1013$, also for column replacements by another sign pattern. The rank-seven filters work modulo 1013 with $\phi^2=\phi+1$ irreducible there. A vanishing dependence coefficient in that filter is an actual zero. No modular inconsistency at a deficient rank is used as an exclusion by that filter.

Where NumPy proposes a rational inverse, all resulting equations and the freely chosen rows are checked again as integer identities. Independence is determined by integer elimination. Neither rounding nor a tolerance decides membership.

## 5. Eliminating the continuous variables

A rank r sign table with n columns leaves $n-r$ freely chosen arrow vectors after linear elimination. For one free vector X, each arrow is $m_i+a_iX$ with coefficients over K. Use four variables, the three coordinates of X and $R=X\cdot X$. For two free vectors X and Y, use eight variables, their six coordinates, $R=X\cdot X=Y\cdot Y$ and $Z=X\cdot Y$. With a common denominator cleared, every arrow, and hence every proposed radius, has the form $m+aX+bY$. In the two-vector case the free columns after clearing have coefficient 4. This accounts for the $16R$ term in [motion.cpp](check/motion.cpp).

Dot products are linear in the lifted variables. For instance,

$$
(m+aX+bY)\cdot(n+cX+dY)=m\cdot n+
 (cn+am)\cdot X+(dn+bm)\cdot Y+
 (ac+bd)R+(ad+bc)Z.
$$

The arrows' required length equalities, the five orthogonality and equal-radius equations for O and the conditions for each possible I are linear tests. For a pair of radii of I, use both signs of $(2\phi-1)(x\cdot y)=\pm x^2$. The program chooses one word from each pair of opposite words, then enumerates triples of distinct word indices for O and searches for six mutually compatible indices for I. The signs of pairwise dot products may vary. It is safe to stop the I search once an extension is found because the subsequent exact check only needs the O triple.

[thin.cpp](check/thin.cpp) tests the one-vector families, including the fully determined cases. It tries every allowed omitted block and every permitted exemption from the equal-length rule. Fixed systems set the extra variables to zero. Full linear rank fixes the coordinates, so the norm equation is checked directly. All 42,407 input records were rejected at each of twelve primes.

### Why the finite-field checks can exclude real solutions

A test at one prime alone could lose rank. The computation accounts for this explicitly.

Fix any proposed real solution, including all its word indices and signs. Consider its *entire* linear system over K, including the constraints for its actual I. Its coefficient and augmented ranks agree, say r. Choose a nonzero r-rowed minor of the coefficient matrix. Here $r\le4$ or $r\le8$. No such choice is needed if the rank is zero.

Both real embeddings of each integer coefficient of 1 or $\phi$ in the parameter tables use component sums bounded by 64, checked by the driver. Thus each constant coordinate after summing arrows has magnitude at most $64(1+|\phi|)<192$ in either embedding. Each variable multiplier has magnitude at most 64. The displayed dot-product formula bounds a linear coefficient by $2\cdot192\cdot64$ or $2\cdot64^2$. Subtracting two rows or forming the signed $\sqrt5$ comparison increases this by a factor below four. Thus the Euclidean length of each coefficient row in each embedding is less than 500,000, with ample slack for the norm and fixed rows.

The minor is an algebraic integer. Its nonzero integer norm has magnitude at most $500000^{2r}$ by the determinant bound in both embeddings. We use distinct primes with a root of $t^2-t-1$. A minor vanishing at the chosen root modulo a prime has integer norm divisible by that prime. The products of the twelve and twenty-four primes respectively exceed $500000^8$ and $500000^{16}$. At least one prime therefore retains full rank for this proposed solution. At that prime the full linear system stays consistent, since every larger augmented minor vanishes identically. Every subset encountered along the actual branch must also be consistent.

For nonlinear exclusions, the pivot rows selected modulo the prime lift to independent rows over K. Solving just those rows with their same unit pivots gives a parametrization whose reduction agrees with the modular computation. Any real solution must satisfy the norm equations in that parametrization. At full rank, a nonzero norm residual modulo the prime excludes the exact point.

At ranks six and seven in the two-vector problem, homogenize the three remaining quadratic equations $X^2=R$, $Y^2=R$, $X\cdot Y=Z$ after solving the pivot rows. There are three or two homogeneous variables respectively. Multiply by every monomial of degree two or one, respectively. If the coefficient matrix spans **all** monomials of degree four or three, the homogeneous equations have no common point with homogenizing coordinate 1. Full row span modulo a prime implies full row span over K by a nonzero minor. This is just linear algebra on monomials. Deficient ranks without such an exclusion are kept. Thus no feasible real branch is lost even when a particular projected view is singular.

For two free vectors the union over the 24 primes has 744 surviving triples. [eliminate.py](check/eliminate.py) solves their linear systems over K, forms the three remaining quadratic equations and eliminates the degree-two terms first. A leftover affine equation is substituted again. In 736 cases the equations give a contradiction in one round. The other eight take two rounds. No numerical solver is used for the verdict.

## 6. Off-center pairs with two independent midpoint differences

In this last case the rational kernel has dimension **exactly** two. The rational span of the arrows is exactly $K^3$ in the chosen coordinates. The center c, being an arrow combination, is also in $K^3$.

### Why we need at least 19 distinct pairs

The squared radii of D, O and I are respectively $3$, a square in K, and $(\phi+2)$ times a square in K. Indeed a linear similarity taking three independent standard radii to their actual radii has entries in K, since source and target vectors do. Its scale has square in K from lengths and cube in K up to sign from its determinant, hence belongs to K.

The element 3 is not a square in $\mathbb Q(\sqrt5)$, as seen by expanding $(a+b\sqrt5)^2$ for rational a and b. The norm of $\phi+2$ is 5, and that of $3/(\phi+2)$ is $9/5$. Neither is a rational square. The three radii are therefore different. Their ten, three and six opposite pairs are all distinct.

### Enumerating midpoint planes

Choose three affinely independent elements of E. Arrange them as three rows. Reverse and permute coordinates so their three-entry columns have canonical sign and sorted order. Constant +1 or −1 columns are impossible because they would remain fixed on the entire plane, leaving seven active arrows with two independent relations and hence rank at most five. Constant zeros are allowed.

[fibers.py](check/fibers.py) enumerates the resulting multisets. It determines all ternary points of each plane by giving the two pivot coordinates every possible ternary value. All are genuine midpoint patterns for any realization of the plane. A plane containing zero belongs to the full-sign case. The program removes symmetrically equivalent choices of the three spanning rows. If a proposed kernel relation has a coefficient larger in magnitude than the sum of the remaining magnitudes, the triangle inequality rules it out because all arrows are equally long.

Let r and s be two independent midpoint differences. Choose two columns with nonzero two-by-two determinant d. Solve those two arrows from the relations r and s in terms of the other six and multiply through by d. This gives an eight-by-six matrix M of quotient coordinates. The actual arrow map factors through M and an invertible rational linear map onto the six rational coordinates of $K^3$.

For each midpoint pattern e enumerate all signed words supported precisely on its zero positions. Project them by M and keep one representative of each nonzero opposite pair. This supplies a finite set T of all possible radius lines with their actual vector magnitudes up to the unknown common transformation. Fewer than 19 pairs cannot suffice. There are 6,453 remaining input records.

### Two cubes determine five directions

Here is the search reduction in [offall.cpp](check/offall.cpp). Among D's ten indexed pairs there are five sets of four that can be oriented to sum to zero. They are the four-radius descriptions of the five inscribed cubes.

| Star | Pair indices |
| --- | --- |
| 0 | 0, 1, 2, 3 |
| 1 | 0, 4, 6, 8 |
| 2 | 1, 5, 7, 8 |
| 3 | 2, 5, 6, 9 |
| 4 | 3, 4, 7, 9 |

Any two stars share one index. Every index lies in two. Equivalently the ten indices can be viewed as the edges joining five stars. The [driver](check/replay.py) checks the list directly and verifies coverage of all 240 flags formed by orienting a shared line, ordering its two stars and ordering the other three lines of the first star. D's symmetries and one swap cover both parity choices.

Every genuine copy must carry these zero-sum relations to T. List all oriented quadruples summing to zero up to an overall sign. Order the directions by repeatedly taking a least-used direction in the remaining quadruples. This ordering only saves work. The earliest of the ten directions in any copy still has both of its stars listed. Orient it as a. Write the two ordered stars as $(a,b,c,d)$ and $(a,e,f,g)$, each summing to zero. Try both parities on the first and all six matches on the second.

For the normalized ten representatives the symbols correspond to

$$
(a,b,c,d,e,f,g,x)=(d_0,-d_1,-d_2,d_3,-d_4,-d_6,-d_8,d_5).
$$

The six vectors $a,b,c,e,f,x$ are rationally independent. The remaining two directions must include $x+b-g$ and $x+f-c$, as the explicit coordinates verify. Bit sets intersect the permissible choices for x. This determines the rational map, including every arrow. The program can stop early if already determined arrows have unequal lengths.

For this projection, testing independence modulo 32,749 is safe. The determinant of six projected directions equals, up to sign, $d^5$ times the eight-by-eight determinant with r, s and the six original signed words as rows. This follows by eliminating the two pivot coordinates. The latter determinant is bounded by $(\sqrt8)^6(\sqrt{32})^2=16384$. The integer d is nonzero with $|d|\le 8$. Neither nonzero factor can disappear modulo 32,749. The prime is checked and a root of the golden polynomial chosen. An exact equality must survive this reduction.

[offexact.cpp](check/offexact.cpp) reconstructs the surviving maps using exact elimination and integer pairs. The screen tested 3,577,629,294 independent placements after pruning, and 150,358 passed the equal-length check. Among these placements 64 passed the O test and 3,146 passed the I test. None passed both. These counts include equivalent representations. No assumption of independence between the two tests is needed.

## 7. Conclusion and scope

Every midpoint set has been treated, and the finite checks exclude D, I and O at a single center with eight equal arrows. The nine-arrow construction adds the cube and tetrahedron at that same center. This proves the claimed minimum subject to the correctness of the described computation. The [proof map](../MAP.md) separates the written arguments, executable exclusions, Lean checks and browser demonstration.
