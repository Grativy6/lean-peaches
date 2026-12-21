# How much freedom is left with five extra arrows?

[Construction and question](README.md) · [Face test](FACES.md) · [Replay map](MAP.md)

**Result in the fixed starting frame.** Any completion must have two masks of the five extras with sums $h,-h$ for some $h\in H$. In particular the entire icosahedron is aligned with the six initial directions. [The second reduction](FACES.md) shows that the octahedron needs at least four masks. These results are computer-assisted. Some algebraic steps have [Lean proofs](MAP.md). The finite classification is separate.

## Coordinates

Put $\phi=(1+\sqrt5)/2$, $p=\phi-1$, $K=\mathbb Q(\phi)$, $W=K^3$, $L=1+p^2=3-\phi$. Use the six representatives $F_i$ of the lines through the cyclic placements of $(0,1,\pm p)$. Reversing any initial arrow leaves the centered list unchanged. Allow even the empty subset for exclusions. The available points are

$$
 H+\sum_{j=1}^5 m_j a_j,\qquad
 H=\left\{\tfrac12\sum_{i=1}^6 \epsilon_i F_i:\epsilon_i=\pm1\right\},
 \qquad m_j\in\{0,1\},\quad \|a_j\|^2=L .
$$

A mask is one binary row m. Its shift is the sum after H. We require the icosahedron I, octahedron O and tetrahedron T at the origin, all with edge $2p$. Their squared radii are $L,2p^2,3p^2/2$ respectively. The other two solids already occur.

The six F vectors are a rational basis of W. Their Gram matrix is $L\,\mathrm{Id}+pM$, with $M$ symmetric, diagonal zero, off-diagonal signs and $M^2=5\mathrm{Id}$. In particular $p/L=1/\sqrt5$. Taking the mean of the two real embeddings of $\|x\|^2/L$ for $x=\sum r_i F_i$ with rational coefficients gives $\sum r_i^2$. This holds for the rotated basis giving I as well. In this calculation the squared norm is the formal quadratic expression in K, whether or not the rotated vectors have entries in K. Multiplication by $\sqrt5$ acts on the coefficients in either basis by M. One can verify this by multiplying the Gram matrix by M.

Let $\Lambda=\sum\mathbb Z F_i$. Every H word belongs to a single coset of $\Lambda$ whose coordinates are all half-odd integers. An integer combination of I tips has integral mean squared norm in the above units. A point in $H+\Lambda$ has mean squared norm in $\mathbb Z+1/2$, because it has six half-odd coefficients. Thus no I tip lies in H. **Every integer relation among masks used for I has even coefficient sum.** For an odd sum it would equate an integer combination of I tips with a member of $H+\Lambda$. In particular a chosen mask cannot equal the sum of two other chosen masks.

Write $r$ for the rational rank of the eleven arrows. O excludes $r=6$ as its three perpendicular radii have determinant of magnitude $(\sqrt2p)^3\notin K$. For any opposite I tips their masks sum to a nonzero relation modulo W. Hence $r\le10$. When $r\le9$, W and its orthogonal image spanning I meet in rational dimension at least three. Their intersection is K-linear, so two K-independent vectors are shared. Their cross product gives the third direction up to sign. The orientation is over K and I lies in W. The [rank ten calculation](OUTSIDE.md) handles the only exception where that argument is unavailable.

## The orientation test with an extra arrow

Assume I lies in W. Choose one mask for each I tip and take an inclusion-minimal cover of the twelve tips by these shifts. Keep one mask per chosen shift. The rank of the masks is at most four since at least one arrow must still be outside W for O. More generally, in rational rank $k$ there are at most $2^{k-1}$ chosen masks. Project onto k independent coordinates. The projected rows generate a free abelian lattice of rank k. Taking the sum of coefficients of any integer representation modulo two is a well-defined nonzero homomorphism on that lattice by the preceding parity argument. All the chosen rows map to one and are distinct modulo twice that lattice, since different binary rows differ by one in some coordinate. This proves the bound.

If there are at most seven groups, [the previous two-chord argument](../turn/PROOF.md#two-differences-are-enough) gives two nonparallel differences shared by I and H. The [exact count](../turn/tally.py) gives 52 candidate placements in five orbits. Each orbit has a representative which rotates around the vertical axis.

With eight groups, either two nonparallel differences still occur or four disjoint pairs must have parallel differences. In the latter case take any of the non-diameter differences among these pairs. For each of the two possible lengths, the set of available H differences is exactly the set of aligned I differences. Both are transitive under the symmetries of the six lines, as [the controls](chords.py) verify. We may use symmetries of H on the output and of I on the input to place that difference vertically in both. The remaining map on the horizontal plane is an orthogonal two-by-two matrix over K.

In all cases, use the resulting representative frame. Write $A=\mathbb Z_{(2)}[\phi]$ for the elements of K with odd denominator in this basis. The horizontal coefficients $c,s$ with $c^2+s^2=1$ belong to A. Otherwise multiply by the least positive power of two clearing both. In $A/2A=\mathbb F_4$ the two numerators have the same nonzero residue. Their sum of squares is their squared sum minus twice their product, divisible by two but not by four. This contradicts the cleared equation. Thus all I shifts lie in $A^3$. This also follows directly for the five known representatives.

## A test at the prime two

Suppose the rational span is $W+\mathbb Qt$, with $t$ the vector of one actual arrow, $t\notin W$. First assume each arrow has form $b+f t$, $b\in A^3$ and f rational with odd denominator. The available positions have the same form.

Write the O representatives as $O_i=b_i+e_i t$, and set

$$
 k=\sum_{i=1}^3 e_i^2>0,\qquad
 w=\sum_i e_i O_i/k,\qquad m=t-w=-\sum_i e_i b_i/k.
$$

Then $\|w\|^2=2p^2/k$ and $O_i-e_iw$ is perpendicular to w. Two independent rational combinations of the three O radii killing the coefficients e are in W. Their cross product is a nonzero rational multiple of $\sqrt2 p\,k w$ up to sign, by the cross-product formula for a scaled orthogonal matrix. So $\sqrt2 w\in W$. For any position of squared length in K its K part is perpendicular to its $\sqrt2$ part. Write the tetrahedron points as $T_j=b'_j+g_j t=u_j+g_j w$ with $u_j\in W$. For any centered regular tetrahedron of this side length,
$\sum T_jT_j^\top=2p^2\mathrm{Id}$ and $\sum T_j=0$. The part of the first identity changing sign under $\sqrt2\mapsto-\sqrt2$ is $v w^\top+w v^\top=0$ for $v=\sum g_j u_j$. Since $w\ne0$, this forces $v=0$. Not all heights vanish, since a tetrahedron wholly in W would put its three orthogonal pair sums of length $\sqrt2 p$ in W as well. Now $\sum g_j T_j=(\sum g_j^2)w$ and the tetrahedron Gram matrix acts by $2p^2$ on the zero-sum row g. Taking squared lengths gives $\sum g_j^2=k$, even if some heights are zero. This height identity also works with any K-valued fixed parts and when t is a rational multiple of an actual arrow.

In the present integral case $g_j=0$ is already impossible since $b'_j\in A^3$ has squared length in A and $3p^2/2\notin A$. Therefore all four coefficients are nonzero in a putative completion.

Let $j=v_2(k)$. Each $e_i$ has valuation at least $\lfloor j/2\rfloor$, since a sum of three squares divisible by four has all three entries even. Each $g_i$ has valuation at least $\lfloor(j-1)/2\rfloor$, since a sum of four squares divisible by eight has all four even. These observations apply after clearing odd denominators and iterating. Thus $2g_i m\in A^3$ by the displayed formula. Every T squared length would be

$$
 \|b'_i\|^2+2g_i m\cdot b'_i+g_i^2 L
$$

in A. Here we used $t=m+w$, $m\cdot w=0$ because t itself is an arrow of squared length L, and $(b'_i+g_i m)\cdot w=0$. This is a contradiction.

## Four independent masks

Their rational nullspace is one-dimensional. The four independent shifts lie in $A^3$, so the rational rank is seven. If any four-by-four minor is odd, solve in terms of the omitted arrow t. All coefficients have odd denominators and the test above applies.

[The mask enumeration](support.py) takes primitive normal vectors of all independent four-row selections from the 31 nonempty masks. It quotients by coordinate permutation and simultaneous reversal of the normal. A one-sided normal is impossible since O needs both signs outside W. Among sets with no disjoint sum relation, if the index (gcd of maximal minors) is even, it is two. Up to those symmetries the normals are

$$
 (-1,0,0,0,1),\quad(-1,-1,0,0,1),\quad(-1,-1,0,1,1).
$$

The same computation finds an inactive unit row which enlarges the mask lattice to index one in the full integral kernel. Its arrow $\beta$ lies in W and has squared length L. Every zero-height position therefore belongs to $A^3+\mathbb Z\beta$ with $2\beta\in A^3$, and has squared length in A. Again no T height can be zero.

Use one active arrow for t. The coefficients are now integers given by the primitive normal up to sign. O has opposite heights, so their magnitudes are at most one in the first two cases and two in the last. The four T heights sum to zero and their squares sum to $k=\sum e_i^2$ as above. In the first two cases $k\le3$ cannot support four nonzero integers. In the last, they have absolute values one or two. The only feasible value is four. Indeed the possibilities are 4, 10 or 16 and only four is a sum of three squares of integers of magnitude at most two. Thus the O heights are $0,0,\pm2$ in some order.

**Eleven enters the eleven-arrow question.** We have $\|w\|^2=p^2/2$. The unit vector $\sqrt2 w/p$ is over K. Take it to the vertical axis by a reflection over K. The K part of t is perpendicular to w and has squared length $L-p^2/2=(4-\phi)/2$. This would be a sum of two squares in K.

Clear denominators to get $2(a^2+b^2)=(4-\phi)c^2$ in $\mathbb Z[\phi]$ with $c\ne0$. Reducing at $\phi=4$ modulo 11 is valid since $4^2-4-1=11$. The only pair of squares summing to zero modulo 11 is zero and zero. Both a and b are divisible by $4-\phi$. Cancel once and the same applies to c. Divide out and repeat, decreasing the absolute norm of the nonzero denominator by a factor of eleven. [Eleven.lean](Eleven.lean) checks this infinite descent. This closes rank four.

## Three independent masks

Here the mask parity argument leaves at most four shifts. [gen.py](gen.py) generates minimal covers in the five representative orientations. Its helper [minimal](../turn/assignments.py) tries each tip set, in decreasing size, keeping all inclusion-minimal covers of size at most four. A shift must be a tip minus some H point. We use the previous [exact shift check](../turn/frames.py), which verifies that no such shift has squared length L. Therefore every mask has at least two members.

Use the subgroup of signed symmetries preserving the chosen I set to identify equivalent shift tuples. Assign them in order to all binary row sets on five arrows, modulo column permutation only. Three distinct masks without an additive relation are independent. For four masks of rank three, the fourth is determined by the first three. Up to permutation and sign, the only possible primitive relations found by the generator have coefficients $(1,1,-1,-1)$, $(1,1,1,-2)$ or $(1,1,-1,-2)$. The cover prefilter uses precisely these alternatives. Every chosen fourth row is then tested using its actual coefficients.

[gen2.py](gen2.py) chooses two arrows $X,Y$ as free rows, computes an integer adjugate and checks the inverse identity. It rejects a fixed vector of incorrect length. After identifying permutations of the same tables this leaves 15,100 systems, with entries $v+aX+bY$, $v\in W$, $a,b\in\mathbb Q$. We still have all the original choices in real space.

### Opposite octahedron tips cancel identically

[formal.cpp](formal.cpp) uses this branch if each chosen opposite pair sums to the zero expression in $X,Y$. Use seven scalar variables, the coordinates of X and Y and $Z=X\cdot Y$. Replacing both squared norms by L makes any squared length or dot product linear. For example the linear part from $v+aX+bY$ and $w+cX+dY$ is

$$
 (aw+cv)\cdot X+(bw+dv)\cdot Y+(ad+bc)Z.
$$

We still require the three quadratic identities defining the norms and Z. The linear system of a true solution has rank at most six since not all coordinates can belong to K. At rank six there is a single free scalar t outside K. Substitution gives three equations on the monomials $1,t,t^2$ which span at least two dimensions over K. Their coefficient matrix must have rank at most one. The program tests this using two-row minors.

The search requires three perpendicular O lines of squared radius $2p^2$ with their opposite tips, then four T tips of squared radius $3p^2/2$ with all mutual dot products $-p^2/2$. No T assignments survive [the fourteen reductions](formal.log).

**Why these reductions suffice.** For a putative successful branch choose a nonzero maximal coefficient minor after clearing denominators. Use 1 for rank zero. The generator checks that a common denominator is at most five, that each constant coordinate block has absolute column sums at most 45 and each variable column at most 20. An H position adds at most ten in each cleared block. Thus a fixed physical coordinate has magnitude at most 150 in both embeddings. Each of six linear coefficients has magnitude at most $2\cdot20\cdot150$ and the seventh at most $2\cdot20^2$. The row norm is below 20,000. By Hadamard the integer norm of the minor is at most $20000^{12}$. The [driver](run.py) verifies that the product of fourteen split primes exceeds this. Some prime therefore preserves rank on the entire true branch, and its augmented higher minors vanish, making every subsystem consistent at that prime. At rank six the chosen modular pivots lift to independent rows and the required quadratic minors still vanish. Distinct tips or lines of the same solid cannot collapse in that reduction, because their prescribed nonzero squared distances remain nonzero. The programs allow extra matches when accidental residue coincidences occur.

### At least one opposite pair needs a further relation

If the two coefficients in a required cancellation are zero, its fixed part must also be zero. Otherwise enumerate the sum of the two extra masks in $\{0,1,2\}^5$ and the sum of two H words, giving 729 possible fixed-base sums. If the table denominator is odd and one of the two resulting integer coefficients is odd, solve that coordinate in terms of the other free arrow. The test at two above already excludes this case.

In the remaining [relation.cpp](relation.cpp) search, substitute for one of $X,Y$ and let the other be t. It is an actual arrow outside W. Every remaining point now has form $m+f t$ with $m\in W$, $f\in\mathbb Q$. Use $\|t\|^2=L$ to make every required product linear in the three coordinates of t. The augmented rank can be at most two. A larger minor modulo 10009 rejects safely. When the modular augmented rank is two but the coordinate rank appears lower, the code checks the coordinate rank directly over K before concluding inconsistency.

Normalize all five coefficients to primitive integer heights by multiplying by a common factor of magnitude D. Write $b$ for the lesser of the total positive and absolute negative heights. The previous height identity requires $k=\sum e_i^2=\sum g_i^2$ positive, even and at most $3b^2$. Evenness follows from $\sum g_j=0$. Whenever two independent rows $u\cdot t=x$, $v\cdot t=y$ occur, their normal $n=u\times v$ gives

$$
 k\left(L\|n\|^2-\|xv-yu\|^2\right)=D^2\,2p^2\|n\|^2.
$$

Indeed the K projection of t is the intersection point of least norm, because the remaining direction is perpendicular to it. The term in parentheses is the squared length of the outside component times $\|n\|^2$. If the reduced denominator vanishes, the code tests the undivided equation. Here $b<58$, the small denominators and eliminated coefficients are units at 10009, and $3b^2<10009$. The comparison with a short list of integers is safe. A minimum of three O lines with formal opposites is necessary now, since a second independent relation would put all generators in W. A distinction between two O lines cannot disappear on reduction. Equality of the height residues forces equality of the integer heights, after which their K difference has prescribed nonzero squared length.

The [remaining rows](other.log) give 538 ordered parameterizations. [final_rows.py](final_rows.py) reconstructs them over K. Their heights are $-1,0,0,0,1$ up to permutation. All attainable heights have magnitude at most one. Thus k must be two and T must have two zero heights. None of the 538 supplies even one zero-height T point at the required radius. This finishes rank three.

## Remaining case

Rank one can supply just one shift, which is never enough. Rank two permits only two shifts. The exact shift table shows that this requires the aligned I placement. Each shift must supply six tips. Precisely the 64 shifts in H supply six, one on each axis, and a complementary choice of six forces the opposite shift. [The face test](FACES.md) starts there. The 76 rank-two parameter tables retained by the generator still contain continuous freedom. They are not successful eleven-arrow designs.
