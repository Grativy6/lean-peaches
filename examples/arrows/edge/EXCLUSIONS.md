# Which nines fail?

[Question and drawing](README.md) · [Replay map](../MAP.md)

These preliminary computer-assisted exclusions reduce the nine-arrow problem to two branches. The [next study](../nine/PROOF.md) closes both.

## The previous nine, without assuming their original groups

[old_nine.py](old_nine.py) reconstructs the previous nine arrows by their defining radicals. Include the empty group. All 512 sums are different. Check the 130,816 pairs for a common midpoint and a common squared diameter. A dodecahedron needs ten opposite pairs at a single squared diameter. Only two candidates meet that necessary test. Both give the old center $(1,1,1)$ to the resolution of the enclosing bins.

| Candidate squared D diameter | Corresponding edge | Eligible I pairs | Eligible O pairs |
| --- | --- | ---: | ---: |
| $12$ | $2/\phi$ | 6 | 0 |
| $12\phi^2$ | $2$ | 0 | 3 |

The displayed values identify the two sizes. The exclusion uses intervals. Every radical and arithmetic operation is enclosed by rounding outwards on the $10^{-24}$ grid with integer arithmetic. Each coordinate of the double center and the squared diameter must land unambiguously in a single $10^{-12}$ bin or the check stops. Equal values cannot fall in different bins. For testing diameter ratios the check uses the entire closed bins, allowing spurious matches. It still finds a missing shell at either scale. This covers arbitrary new groups, orientations, centers and common positive edge lengths for those nine fixed vectors. [Result](old_nine.py).

## Rational coordinates in a proposed new design

Use D, I, O, C and T for the dodecahedron, icosahedron, octahedron, cube and tetrahedron. Write $K=\mathbb Q(\sqrt5)$, $\phi=(1+\sqrt5)/2$, $p=\phi-1$. Translate the origin to half the sum of all arrows and put $v_i=a_i/2$. Available positions now have the form $Vb=\sum_i b_i v_i$ with $b_i=\pm1$. We allow the empty group in the exclusions. The common center may still be some $c\ne0$ in this frame.

Use one global similarity placing the centered D vertices at $(\pm1,\pm1,\pm1)$ and cyclic rotations of $(0,\pm p,\pm\phi)$. Their edge is $2p$. Their differences span $W=K^3$ over the rationals, since sign changes give both $2e_j$ and $2\phi e_j$ on each axis. Write $r$ for the dimension over $\mathbb Q$ of the span of the nine half-arrows. This counts rationally independent vectors in real 3-space.

**I also spans W.** The centered I vertices span a rotated copy of $K^3$ over the rationals, using the standard coordinates $p(0,\pm 1,\pm\phi)$ and cyclic rotations. The intersection of the two spaces has rational dimension at least $12-r\ge3$. Both are vector spaces over K, so the intersection contains two K-independent vectors. Two vectors with K coordinates independent over K are also linearly independent over the reals by the minors test. The orthogonal transformation from standard I to this I therefore sends two independent K vectors to K vectors. It sends their cross product to the cross product of the images up to a sign. This is a K basis, so the whole matrix has entries in K.

**O and T each need a coordinate outside K.** The O axes give three mutually orthogonal radii of squared length $2p^2$. For T take half the sum of one centered vertex and each of the other three. The three results are mutually orthogonal with squared length $p^2/2$. Three orthogonal K vectors with a common squared length $s$ in K would have determinant with square $s^3$. Dividing this determinant by $s$ would give a square root of $s$ in K. But $\sqrt2$ is outside K, by squaring $a+b\sqrt5$ with rational $a,b$. Thus $7\le r\le9$.

If $r=7$, then C has all coordinates in K. Its three independent axis vectors have length $p$ and their rational span intersects W in at least two independent directions. Their rational preimages in the standard cube are real independent. Apply the cross-product argument again.

## The signed table at the natural midpoint

For the next checks assume $c=0$. Opposite vertices may be encoded by complementary groups. Choose **any** one word for each of ten D representatives and put those words in a $10\times9$ sign matrix S. Let D₀ be the $10\times6$ rational matrix giving coefficients of 1 and $\phi$ in the ten coordinates. The column space of S contains the column space of D₀. Indeed, any rational relation on the rows of S must hold on their images. If $d=\operatorname{rank} S$, then $6\le d\le6+(9-r)\le8$, since the restrictions of V to the row space have rank six.

[The enumeration](exclusions/options.py) verifies the integer projector $20(I-D_0(D_0^tD_0)^{-1}D_0^t)$ by multiplication, scaled idempotence, symmetry and rank. Up to reversal there are $2^9=512$ possible columns. Twelve have zero residual. The rest determine 135 lines of residuals and 4,040 planes. Using only [actual Gram symmetries](exclusions/columns.py) of D reduces these to six lines and 84 planes. Use residual dimension $d-6$ to select the eligible columns. The same normalization is used throughout, except for the explicit doubling below.

## Rank eight fails

Here $r=7$. Choose eight independent columns of S. Write the remaining column as their rational combination with coefficients $f_i$. On solving the eight-column system for D, write the fixed solutions as $m_i\in W$. The nine arrows in the signed frame are $m_i-f_i t$ and $t$. We have $t\notin W$. Every sign word that lands in W must cancel its coefficient of $t$. In particular the signed sums of the eight fixed vectors must cover both I and C.

[The eight-column test](exclusions/shells.cpp) restricts the family to eight independent row positions. The determinant of an invertible sign matrix there is $128\ell$ up to sign with $1\le\ell\le32$ by row subtraction and Hadamard's bound. These possible signed values remain distinguishable modulo 1009. We may require $4\mid\ell$ for the following reason.

The lattice of all integer words whose entries have the same parity has index 128 in $\mathbb Z^8$. The lattice generated by the eight chosen rows has index $\ell$ inside it. If $4\nmid\ell$, write $\ell=m$ or $2m$ with $m$ odd. Multiplication by m sends this last quotient into a group of order at most two. Take one sign word apiece for D, I and C. Two words $x,y$ have the same image after multiplication by m. Then both $m(x-y)$ and $m(x+y)$ are in the row lattice. Each has even coefficient sum in the row basis, by parity of the entries. Their images have dot product zero modulo 2 in $\mathbb Z[\phi]$ because all D dot products are congruent to 1 there. Thus the two squared radii would coincide modulo 2. But $3$, $3-\phi$ and $6-3\phi$ are pairwise different modulo 2.

Next require six axes for I of squared length $3-\phi$ with pairwise dot products $\pm p$ and four for C of squared length $6-3\phi$ with dot products $\pm p^2$. A modular match can be spurious, but an exact equality passes. The code skips the angle filter on very large buckets, which only retains extra cases.

For the last [exact test](exclusions/plane.py), at least one $f_i$ must vanish. Otherwise each $m_i\cdot t$ belongs to $K+\mathbb Q\lVert t\rVert^2$ by the equal-length equation. The $m_i$ span W, so for any coordinate $t_j$ outside K, both $t_j$ and $\phi t_j$ would lie in a space of rational dimension at most one modulo K. They are independent modulo K. This argument also applies to any family of equal arrows in $W+\mathbb Q t$ by taking t to be one of the arrows outside W and writing the others as $m_i-f_i t$.

The common squared length R now lies in K. For $f_i\ne0$,
$$2f_i m_i\cdot t=\lVert m_i\rVert^2+(f_i^2-1)R.$$
If three active $m_i$ were K-independent this would force t into W. The active vectors thus lie in a K-plane, of rational dimension at most four. At least two inactive ones are needed. The exact Gram and norm tests reduce 15,420 bases to 112 and then 448 candidate expansions. Cauchy–Schwarz and consistency of the displayed linear equations reject all 448. [Run](exclusions/replay.py).

## Rank seven fails

[Rows](exclusions/rows.cpp) chooses a basis of seven columns and two more, allowing repeats. It keeps the greedy independent basis in the sorted multiset, and identifies multisets only under symmetries preserving that family. For two unknown arrows X and Y, the vectors are $m_i+a_iX+b_iY$ over K with rational $a_i,b_i$. Lift to eight variables, the six coordinates, $R=X^2=Y^2$ and $Z=X\cdot Y$. Here $X^2$ denotes squared length. Every required Gram entry is linear.

[Angles](exclusions/angles.cpp) first permits an I already on words with both multipliers zero. Otherwise all the moving I words must use a single combination $U=X+hY$ or $U=Y$ in W. Two independent combinations would put every arrow in W. We have $r=7$ in this case and the moving C words must use the same combination. Test all such slopes. For points $x_i+u_i U$ and $x_j+u_j U$, the combination $u_j x_i-u_i x_j$ cancels U. Its squared length must agree with the proposed radii and one of the allowed dot products. The check also imposes joint linear constraints on U and $U^2$.

Here is the reason for the plane and inactive-count filters in that test. At rank seven write the three O radii as $w_j+d_j t$ with $w_j\in W$, rational $d_j$ and some $d_j\ne0$. Put $D'=\sum d_j^2$ and $t_0=\sum d_j(w_j+d_jt)/D'$. Each radius minus $d_jt_0$ is in W and perpendicular to $t_0$. Two independent rational combinations of the radii killing d are in W. Their cross product is a nonzero K vector parallel to $t_0$. More precisely this cross product is a nonzero rational multiple of $\pm\sqrt2 p D' t_0$, by the cross-product formula for a scaled orthogonal matrix. Thus $t_0\in\sqrt2 W$.

Write the arrows relative to $t_0$ instead of t. The preceding one-outside-arrow argument gives an inactive arrow and puts the common squared length in K. For every active arrow, its K part is perpendicular to $t_0$ by the irrational cross term in its norm. Before this recentering the active parts may have a common shift times the outside coefficient. In the slope parametrization the free outside variable is itself an arrow. **Its K part is already perpendicular**, so the active parts after subtracting its multiples remain perpendicular. This forces the rows of three fixed coordinates and a U coefficient for active arrows to have rank below four. The projections of inactive arrows onto the K normal $t_0/\sqrt2$ span K over the rationals because the arrows span W within their rational span. Any signed O radius has K part perpendicular to that normal, giving a signed zero relation on these projections. Hence at least three inactive arrows are necessary.

[The final test](exclusions/radii.cpp) tries three perpendicular O axes and asks for the required counts of T, C and I rays with all their respective radii and possible mutual angles within each solid. T uses absolute dot products, a relaxation. The search considers the 256 signed rays up to reversal. [All 24 reductions](exclusions/rankseven.py) reach zero.

**Consequence.** At the natural center, the D table must have rank six for *every* choice of its ten words. Each of its columns therefore lies in the space of D₀. If one corner had a second word, changing just that row would give a column difference supported on one row. No such nonzero vector is in this space. Each row is a linear combination of other rows, for example via one of the inscribed cubes. Thus each D vertex must have a unique history. Its opposite uses the complementary group. This conclusion uses the natural center.

## Nine rationally independent arrows fail at any center

For opposite points with words $b,b'$ the midpoint has word $(b+b')/2$. If V is injective over the rationals these words are identical for all opposite pairs. A fixed nonzero entry would make one chair unnecessary for D, I and O, contradicting the previous eight-arrow exclusion. If no such entry occurs, the center is natural. More generally, at a different center any nine-arrow solution needs **two distinct midpoint words**. Subtraction gives an integer relation with coefficients of absolute value at most two.

In the independent case the signed D table has rank six. Since I lies in W and the coordinate words are unique over the rationals, each of the nine coordinates on W is a rational linear functional. Project onto any six independent ones. [The exact six-column check](exclusions/folded.py) tries all 494 bases among the twelve admissible columns. Only one basis can supply twelve signed words at the I radius. Every independent subset must pass, so every column must repeat one of those six up to sign. An extra different column could replace a member of the basis.

Now double the signed vectors and all lengths. Each group of equal sign columns sums to a vector of squared length $L=\phi+2$. A singleton exists, so every individual vector has squared length L. The 56 multiplicity assignments reduce by symmetries to four cases. They split one vector into four, two into three and two, or three into pairs in two inequivalent ways. There are three free vectors. The other members follow by subtraction.

The four T words must sum to zero in every chair because their images sum to zero and V is injective over the rationals. Each chair therefore gives one of three pairings of two plus signs and two minus signs, up to reversal. Partition by these three types. The signed sum within each part is half the sum of two T vertices. These three sums must be orthogonal with squared lengths $2p^2$. A part cannot be empty or a singleton. [The partition test](exclusions/tetra.cpp) tries all 122,752 signed partitions per split up to part ordering and part signs, pruning by Gram symmetries. It imposes the lengths, the T constraints, three perpendicular O rays of squared length $8p^2$, and at least four C rays of squared length $12p^2$. The last test drops mutual C angles. With the three norms fixed, the lift has nine coordinates and three cross terms. [All four cases fail](exclusions/replay.py).

## Why the modular rejections work

A real solution specifies a branch of sign choices and an entire compatible lifted linear system over K. Some coordinate lies outside K, so the rank is strictly less than the number of unknowns. Choose a nonzero maximal coefficient minor. The distinct split primes used by the programs have product greater than $10^{96}$. For the three-vector test the two embeddings have row norms below 10,000, since each column in the parameter table has absolute sum at most 12 and the variable columns divide by two. The minor's nonzero integer norm is bounded by $10000^{22}$. For two vectors, a seven-column sign basis has determinant divisible by 64 and absolute value below 908, and so do its sign replacements when nonzero. The inverse entries have denominator dividing twice the absolute determinant divided by 64, by cofactor divisibility. Clearing that common denominator gives coordinate coefficients of magnitude at most $7\cdot 6^3/32<48$ in each rational block and free multipliers at most 28. For a signed sum the fixed part has coordinate magnitude below $9\cdot48\cdot3=1296$ in either embedding and the free multipliers are at most 252. The dot formula bounds the row norm by $2\,000\,000$ with these estimates. For example six coordinate coefficients are at most $2\cdot1296\cdot252$ each and two more at most $2\cdot252^2$. Subtracting a unit arrow norm for equal lengths adds only a small term. The minor norm is at most $2000000^{14}$. The slope denominators are units at these primes, using sign replacements divided by 64 before taking ratios.

At least one prime retains the full coefficient rank because a lost nonzero minor would make its norm divisible by that prime. At that prime all augmented minors above the true rank vanish, so every subsystem on the solution branch is consistent. Slope equations are linear consequences of the same equations under the substitution $U^2=(1+h^2)R+2hZ$, or $U^2=R$ for the vertical slope.

Nonzero pivot minors modulo a prime lift to nonzero minors over K. Use just these independent rows to parametrize all remaining coordinates. A uniquely determined value of the slope variables must respect its norm equation. In the main lifts homogenize the equations identifying each free vector's squared norm and all cross terms. With one or two free scalar variables there are three or six homogeneous quadratic monomials. The exact monomial values span at least two dimensions over K, since one monomial is 1 and the coordinates cannot all be in K. Therefore the quadratic coefficient rank is at most one or four respectively. Rejecting higher rank modulo a prime is sound by the same minor argument. Lower ranks are retained. No numerical tolerance certifies an exclusion.

## Unresolved

The [table generator](exclusions/sixdata.py) leaves 546 rank-six families at the natural midpoint. Other centers can have multiple midpoint words. The [dependent-nines argument](../nine/PROOF.md) handles both. The [minimum without a fixed frame](../README.md#unresolved) remains open between 10 and 12.
