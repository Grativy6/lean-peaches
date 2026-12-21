# A common edge rules out nine equal arrows

[Problem and last pentagon](README.md) · [Replay map](MAP.md) · [A restricted ten](TEN.md)

**Claim.** No list of at most nine equal-length nonzero vectors in three-dimensional real space can supply all five regular solids by subset sums at one center and one positive edge length. We even allow the empty group for the exclusion. The argument is computer-assisted. The finite checks require the earlier work specified in §1. They use exact arithmetic for eliminations, including for families with continuous parameters. [ThreeShells.lean](ThreeShells.lean) checks the real identities of §2 and the final five lines of §6. The full reduction and enumeration are separate.

## 1. Which coordinates are forced?

Write $v_i=a_i/2$ for the half-arrows, $Vb=\sum_i b_i v_i$. Subtract half the total arrow sum. Available points now have $b_i=\pm1$ and the center is some $c$, possibly nonzero. A radius of a centrally symmetric solid is half the difference of two such points. Set $\phi=(1+\sqrt5)/2$, $p=\phi-1$, $K=\mathbb Q(\phi)$ and $W=K^3$. Use a single similarity to place the dodecahedron D, relative to $c$, at the cube $(\pm1,\pm1,\pm1)$ and the cyclic permutations of $(0,\pm p,\pm\phi)$ with independent signs. Use one representative of each opposite pair. Let $D_0$ be the ten rows of six rational coordinates, constant part first, then the coefficient of $\phi$. The common edge is $2p$. All other orientations, including reflections, are free.

| Solid | Squared radius | Required inner products between representatives of different axes |
| --- | --- | --- |
| Dodecahedron D | $3$ | Use the actual coordinates |
| Icosahedron I | $3-\phi$ | $\pm p$ |
| Cube C | $3p^2$ | $\pm p^2$ |
| Octahedron O | $2p^2$ | $0$ |
| Tetrahedron T | $3p^2/2$ | $-p^2/2$ between oriented corners |

Call the dimension of the rational span of the half-arrows $r$. The D differences span all of W over the rationals by coordinate sign flips. Likewise the six I axes are an orthogonal image of the six lines obtained from $(0,\pm p,\pm1)$ by cycling. They span $RW$ for an orthogonal $R$. These two rational six-spaces inside a space of dimension at most nine intersect in rational dimension at least three. Their intersection is K-linear, hence has dimension at least two over K. Choose two independent vectors there. Their preimages under $R$ are in W. Cross products give a third basis vector and image in W, with sign determined by the determinant of $R$. Thus $R$ is defined over K, and the I axes also span W. In particular they are rationally independent.

The three O radii cannot all lie in W. Their matrix would have determinant $\pm(\sqrt2 p)^3\notin K$. Indeed squaring $a+b\sqrt5=\sqrt2$ with rational coefficients forces $ab=0$ and neither remaining rational square is possible. Thus $r\ge7$. When $r=7$, C is in W as well. Its three edge directions scaled by $p$ span a rational three-space meeting W in at least two rational dimensions. The two combinations are real independent because their preimages in the standard cube frame have rational coefficients after dividing by $p$. Apply the same cross-product argument. This also gives a cube frame over K.

**Dependencies.** We use [the earlier exclusion of eight](../center/LOWER.md) for D, I and O alone, at arbitrary scales and center. Fewer arrows can always be padded. In the natural-center case we also use [the previous restrictions](../edge/EXCLUSIONS.md) on the rank of a D sign table and the balanced tetrahedron calculation. The earlier note states a weaker overall result. We use only the indicated subcases. The [replay map](MAP.md) gives the exact files.

## 2. A rational sign test

**Lemma.** When D, I and C have frames over K at this scale, no rational-linear functional on W has absolute value one on all three sets of radii.

Write such a functional as $f(x)=\operatorname{Tr}_{K/\mathbb Q}(v\cdot x)$. This is possible coordinate by coordinate since the trace pairing on $1,\phi$ has matrix $\left(\begin{smallmatrix}2&1\\1&3\end{smallmatrix}\right)$ of determinant five. In each solid's standard frame let $u$ be the transformed vector of coefficients and $w$ its algebraic conjugate. Both squared lengths are invariant across the frames, since conjugation preserves orthogonality. Use a prime for algebraic conjugation and abbreviate

$$
 X=u+w,\qquad P=pu+p'w,\qquad L=\phi u+\phi'w.
$$

Averaging squares on the four box lines in D gives $\|X_D\|^2=1$. Adding the plus and minus readings squared on each coordinate rectangle gives $\|P_D\|^2+\|L_D\|^2=3$. Direct expansion gives, in every frame,

$$
 4\|X\|^2+2(\|P\|^2+\|L\|^2)=10(\|u\|^2+\|w\|^2).
$$

So the common sum of squared lengths is 1. The I rectangles similarly give $\|P_I\|^2+\|X_I\|^2=3$. This sum transfers to the C frame because

$$
 4(\|P\|^2+\|X\|^2)=(10-2\sqrt5)\|u\|^2+(10+2\sqrt5)\|w\|^2 .
$$

The C box now gives $\|P_C\|^2=1$, hence $\|X_C\|^2=2$. In that frame the expansion

$$
 \|3P+2X\|^2+3\|P\|^2+14\|X\|^2=30(\|u\|^2+\|w\|^2)
$$

forces $\|3P+2X\|^2=30-3-28=-1$. This is the contradiction checked by `ThreeShells.impossible`. The [stronger odd-integer variant](ODD.md) is optional. We did not rely on it for the final run.

### When there is only one direction outside W

Suppose $r=7$ and the arrows have equal squared length $\rho$. Use one actual half-arrow $t\notin W$ to write $v_i=m_i+f_i t$ with $m_i\in W$ and $f_i$ rational. The $m_i$ span W over the rationals. Call a column inactive if $f_i=0$.

If none are inactive, expanding the norms with $\|t\|^2=\rho$ puts every $m_i\cdot t$ in $K+\mathbb Q\rho$. The same then holds for $t_j$ and $\phi t_j$ for each coordinate $j$. Choose a $t_j\notin K$. Modulo K these two values are rationally independent, a contradiction. Thus $\rho\in K$. For every active column $m_i\cdot t\in K$, so their $m_i$ span at most two dimensions over K. Otherwise three equations would put $t$ in W. Their rational span has dimension at most four. **At least two columns are inactive.**

For full signed sums giving D, I and C there must be **at least three**. With exactly two, the two inactive parts would be independent modulo the rational span of the active parts. Every rational relation among the arrows would have zero coefficient at both inactive places. Reading either coefficient would descend to a rational functional on W taking just signs on the three solids, contradicting the lemma. We use only the two-column conclusion when omissions are allowed.

## 3. The natural center

Here $c=0$. Every radius is a full signed sum. Choose one sign word for each D representative, forming the rows of a table $S$. Its column space contains the six columns of $D_0$, since every rational relation among its rows kills $D_0$. Its rank is at most $6+9-r\le8$ by restricting the synthesis map to the row span. The earlier [rank-seven and rank-eight checks](../edge/EXCLUSIONS.md) leave rank six only. This applies to every selection of the words. If one D point had a second word, replacing just that row would produce a nonzero column difference supported at a single row inside the column space of $D_0$. Removal of any row leaves rank six, excluding that possibility.

There are twelve full sign columns in this space up to reversal. [sixdata.py](../edge/exclusions/sixdata.py) runs through multisets of nine, up to verified D symmetries, chooses six independent columns, and solves for them in terms of the other three. The matrix identity $SM=[2D_0\mid 0]$ and the free rows $[0\mid 2I_3]$ certify the resulting parameterization. Dropping inconsistent fixed lengths leaves 546 families. In this paragraph and the next three cases double the vectors. A signed I word has the form

$$
 b_j+u_{j1}X+u_{j2}Y+u_{j3}Z
$$

with $b_j\in W$, three free vectors $X,Y,Z$ and rational multiplier row $u_j$. The six chosen I words all lie in W. The multiplier rank is therefore 0, 1 or 2. Rank three would force every vector into W, impossible for O. The rank refers to the multipliers, independent of spatial dimension.

### Zero

Every chosen I word annihilates the kernel of $S$ and belongs to its row space. Restrict to any independent six columns. The same row combinations applied to the D positions give the I positions as signed sums of the six folded vectors. [folded.py](../edge/exclusions/folded.py) finds only one of 494 bases with twelve points at the required radius. By basis exchange every other column must repeat a member of this basis, possibly reversed. The 56 positive multiplicities summing to nine reduce to four types. A singleton exists. Every folded vector, hence every individual vector in this scale, has squared length $\phi+2$.

The sum of the four T words is $2h$ for $h\in\{-2,-1,0,1,2\}^9$, and $h$ has zero image. For $h=0$, [the earlier partition test](../edge/exclusions/tetra.cpp) applies directly. Independence was used there to deduce the repeated columns and balanced signs. The test itself requires only those two facts. For $h\ne0$, [relation.cpp](check/relation.cpp) enumerates all $5^9$ choices per split up to verified signed permutations and simultaneous reversal. The relation has form $b+\sum c_j X_j/2=0$ with the $X_j$ individual doubled vectors. The multiplier cannot vanish since the folded vectors form a rational basis and the nine-column parameter matrix is invertible. Require $4\|b\|^2\le(\phi+2)(\sum|c_j|)^2$ by the triangle inequality. There are 103,574 cases.

Eliminate one free vector by this relation. [folded.cpp](check/folded.cpp) enumerates four ordered-by-mask T words with exactly $2-h_i$ minus signs in column $i$. The remaining counts force the fourth word. Impose the signed T products, three orthogonal O lines and four C lines with their required products. [No survivors](affine-final.log) by §7.

### One

Select the first moving I word $v$ and a nonzero entry $e$ of its multiplier. Each other multiplier is proportional with corresponding entry $a_j$. Thus $w_j=e v_j-a_jv$ is known. Write $F=4p$, $J=4(3-\phi)$ and $v\cdot v_j=s_j F$ with $s_j=\pm1$. Then

$$
 v\cdot w_j=e s_j F-a_jJ,\qquad
 w_j\cdot w_k=e^2(v_j\cdot v_k)-e(a_j s_k+a_k s_j)F+a_j a_k J .
$$

Use these equations, including the diagonal case, to enumerate compatible assignments in [line.cpp](check/line.cpp). The five $w_j$ are rationally independent because the six I vectors are. At least three are K-independent. Solve for $v$ by Cramer's rule. This fixes one combination of the free vectors. From 193,451 sextets come 17,117 distinct constraints. [line.py](check/line.py) leaves 7,770 after fixed lengths, then 3,370 after requiring a compatible fixed I and unique D words. [twovectors.cpp](check/twovectors.cpp) imposes the other lengths and O, T, C, I tests of §7. [No survivors](line-final.log).

### Two

Take the first moving word and first later nonparallel moving word. Divide all multiplier rows by four, which is checked to be exact. If the pivot rows are $u_i,u_j$, choose a nonzero two-column minor $d$. Each remaining row satisfies $d u_l=a u_i+b u_j$ with integral $a,b$. The rank is now $r=7$, since only one free vector can remain outside W. Require three inactive columns by §2.

Choose standard doubled I vectors $g_0,g_1$ for the pivots, allowing a sign on the second. Their possible dot product determines the orbit of the ordered pair, verified in [flags.py](check/flags.py). For the other four axes [two.cpp](check/two.cpp) assigns distinct words and signs, requiring the Gram matrix of $d b_l-a b_i-b b_j$ to match that of the corresponding combinations of standard vectors. The four combinations are rationally independent, so at least two are K-independent. Use that pair and their cross products with either sign to recover the orthogonal map. Solve for the two pivot combinations. One free vector remains, chosen as a doubled arrow outside W.

Require equal inactive lengths and augmented rank at most two for the remaining length equations in that vector, reduced modulo 10009. Higher rank would be impossible over K. The [9,347 remaining parameterizations](shapes-replay.log) are checked by [plane_test.py](check/plane_test.py) over K. Of these, 9,235 lack enough cube radii and 16 fail the cube angle test. The last 96 give inconsistent linear equations of coefficient rank one. None works.

## 4. Shift the center without losing histories

Now $c\ne0$. Take **all** possible midpoint words

$$
 E=\{e\in\{-1,0,1\}^9:Ve=c\}.
$$

For opposite vertices with words $b,b'$, their midpoint has $e=(b+b')/2$ and their centered radius has word $(b-b')/2$. Exactly the zero positions of $e$ carry signs in the radius word. Conversely every such signing gives a pair. T has no opposite pairs and will not be used in the shifted-center cuts.

A column with a constant nonzero entry in E could be removed from all D, I and O pairs, with one translation of their center. This contradicts the earlier exclusion of eight equal arrows. Hence E is not a singleton. Its affine dimension is at most $9-r\le2$. On a line, three or more ternary points must be exactly three equally spaced points, since a varying coordinate takes all three values. All varying coordinates at the middle point are zero. So are all constant coordinates. This would give $c=0$. It remains to handle exactly two midpoint words, or an affine plane.

## 5. Exactly two words

After reversing individual columns the two patterns have the following blocks.

| | U | X | Y | Z |
| --- | --- | --- | --- | --- |
| First | 0 | +1 | 0 | +1 |
| Second | 0 | 0 | +1 | −1 |

Then $\Sigma X-\Sigma Y=-2\Sigma Z$, where each sum is over half-arrows. The two possible supports of the radii are $U\cup X$ and $U\cup Y$. These positions must span at least seven rational dimensions by D and O, so $|Z|\le2$.

When both X and Y occur, use the change of signs in [the eight-arrow proof, §3](../center/LOWER.md). For the X and Y coefficients $s_i,t_j$, one block is zero and the other signed. Keep U. Put $s_i+t_1$ on $x_i$ for $i>1$ and $t_j+s_1$ on $y_j$ for $j>1$. Put the two remaining signs $s_1+t_1,s_1-t_1$ on

$$
 H=(x_1+y_1-\sum_{i>1}x_i-\sum_{j>1}y_j)/2,\quad
 J=(\Sigma X-\Sigma Y)/2=-\Sigma Z .
$$

Expansion recovers each original radius. Allow all sign assignments independently. With zero or one member of Z this gives eight signed generators with at most one exceptional length, allowing zero for that exception. With two, it gives only seven generators of arbitrary length. Seven would be rationally independent by §1. Any coordinate would give a sign functional on D, I and C, impossible by §2.

When X is empty, the other case following by exchange, Z cannot be empty since $c\ne0$. If $|Z|=2$, at most seven active positions remain. A U coordinate reads signs on all radii. If U is empty every nonzero radius uses all Y coordinates, with the same contradiction. If $|Z|=1$ there are eight equal active generators. The Y block can be omitted as a unit, and some signed sum of this block has length twice the common length. At least two Y members are needed. Two must coincide after reversal by equality in the triangle inequality, so their omission can be replaced by opposite signs. This is already covered by the full-sign test. In the genuine omission case $|Y|\ge3$. With U empty only full signs give nonzero radii.

**What the two eight-column tests enumerate.** Except for the possible zero or different length in the full-sign case, these are just the two cases described above. Select a D word per axis. Since their synthesis has rank at least seven on eight generators, the D table has rank six or seven. For a partial-support table the Y columns have the same nonempty support among the ten rows. If they were all zero the at most five U columns could not give D. Full support is allowed too.

The [column generator](../edge/exclusions/options.py) uses a symmetric integral matrix $P$ with $P D_0=0$, $P^2=20P$ and trace 80. Four independent rows determine the residual of each column modulo the space of $D_0$. Rank six requires residual zero. Rank seven requires one common projective line of nonzero residuals. Enumerate signs on each allowed support up to reversal, and take support representatives under the verified D symmetries. With a full D table one must still test omissions in the other solids.

* **Rank seven.** The total rational rank is seven and C and I are in W. Choose any seven independent columns. The omitted generator must be outside W, since solving for the other seven in terms of it would otherwise put all in W. For any C or I word its coefficient after substitution must vanish. Thus projecting the word onto the selected seven columns and setting the omitted generator to zero preserves that radius. At least two positions of an optional block of size three or more survive the projection. Independent columns must be distinct up to sign. [sparse7.py](check/sparse7.py) and [projection.cpp](check/projection.cpp) test 78,848,894 invertible bases from 1,139 families, including all allowed choices of the omitted block when D is full. A nonzero determinant has magnitude at most $7^{7/2}<1009$ by Hadamard, so reduction at 1009 is safe. Require six I directions and four C directions with their Gram tests. All [22 matches](shapes-replay.log) require exactly **one** omitted position. None is admissible.
* **Rank six, full signs.** [reduced.py](check/reduced.py) designates each possible exceptional column in turn and includes it in the six-column basis. The two free generators have the common length. [twovectors.cpp](check/twovectors.cpp) uses O, C and I. [All 2,018 tables fail](affine-final.log).
* **Rank six, optional block.** [sparse6.py](check/sparse6.py) guarantees the elimination identities by multiplication. [omission.cpp](check/omission.cpp) tests 5,135 tables, including all allowed masks for full D. Require the signed length of the omitted block, O, C and I. If a fixed I and D already occur with full words, at least one O direction must omit the block or eight equal arrows would already supply D, I and O. [No survivor](affine-final.log).

In the last test a moving I word fixes a combination $U=X+hY$ in W, or $U=Y$ for the vertical choice. Two independent combinations would put every generator in W. Hence all chosen moving I words have the same slope. Then $r=7$, C is also in W and shares the slope whenever moving. Writing the generators $m_i+a_i U+b_i t$ with $t$ the other free generator, at least two $b_i$ vanish by §2. For the others the rows $(m_i,a_i)$ have rank below four since their image $m_i+a_i U$ spans at most a K-plane. The test permits all-fixed I without these restrictions. In the moving case it also checks inner products after cancelling U between pairs of readings, and the four-variable linearization in $U,\|U\|^2$.

## 6. A plane of midpoint words

Now $r=7$. Two independent differences of E give **all** rational relations. The induced map from the rational seven-dimensional quotient to the physical positions is injective over the rationals. Consequently the D relations hold as exact relations in this quotient. This is why a combinatorial test suffices even though the original vectors may be arbitrary real vectors.

1. [centers.py](check/centers.py) chooses three affinely independent midpoint witnesses. Enumerate nine columns of ternary triples up to reversal, column permutation and reordering the witnesses, excluding constant nonzero columns. Two pivot coordinates enumerate every ternary point of their affine span. Drop a proposed zero center, impossible triangle inequalities in the kernel, and sets too small for the 23 distinct D, I, C, O axes. If more than one triple spans the plane choose the least representative. Eliminate two pivot columns, multiplying through by the pivot determinant $d$. Write $M$ for the nine integer rows of the resulting quotient map and $P$ for all eligible signed radii in that quotient up to reversal. This gives 18,826 patterns.
2. [symmetry.py](check/symmetry.py) rejects 3,597 with rational radius rank below seven and 11,220 with a quotient coordinate taking constant nonzero absolute value. A further 2,748 have an integer linear combination of coordinates with the same property. Dividing by that value contradicts §2. Floating arithmetic may suggest such a witness, but the rejection requires exact equality on every row. There are 1,261 remaining inputs. Use only permutations verified to act linearly on the quotient, to preserve the nine arrows up to sign and permutation, and to permute the actual allowed radius lines.
3. The ten D lines contain five four-line sets with a signed zero sum. Call these sets stars. Any two stars meet in exactly one line and every line belongs to two stars. [flags.py](check/flags.py) checks the signed frame symmetry on all 240 choices of ordered stars, oriented common line and ordering of the other three first-star lines, allowing exchange of the first two. [stars.cpp](check/stars.cpp) chooses the earliest orbit represented among the ten lines and an orbit representative $a$ in it. The two stars through $a$ are unordered, so take their lexicographically least pair under the stabilizer of $a$ up to sign. Reverse each star as needed to agree on $a$. This leaves 45,715,485 pairs. All possible second-star orders are tested, along with the two orders needed on the first.
4. In the zero-based D ordering of [columns.py](../edge/exclusions/columns.py) the oriented stars are $a,b,c,d=D_0,-D_1,-D_2,D_3$ and $a,e,f,g=D_0,-D_4,-D_6,-D_8$, now writing $D_j$ for a point. A sixth independent line $x=D_5$ must allow $x+b-g=D_7$ and $x+f-c=D_9$. Look up both differences in P. Rows $a,b,c,e,f,x$ determine the quotient images except for a seventh, free coordinate $t$. Each coordinate direction times $d$ is an original arrow up to sign. Thus $t$ is outside W, with squared length $\rho/d^2$. Require at least two inactive positions by §2, equal fixed lengths, augmented rank at most two on the remaining length equations, and enough C and I radii.
5. The determinant of seven quotient rows is, up to sign, $d^6$ times the determinant of the original seven word rows stacked with the two kernel rows. This follows by eliminating the two pivot columns. The latter determinant has magnitude at most $3^7 6^2=78732$ by Hadamard. Here the word rows are radius words or individual unit rows, and the kernel rows are differences of ternary words. The prime 80021 preserves all nonzero such determinants, including those detecting a nonzero free coefficient. A higher augmented rank or a failed norm equality after reduction rules out exact equality.
6. [Fourteen cases remain](complete-stars.log). [last.py](check/last.py) verifies an integer inverse identity and recovers each generator exactly as $m_i+f_i t$. Thirteen cases have $2v_a=\pm v_b\pm v_c$ with the two endpoints distinct even up to sign, checked as exact coefficient rows. Equal lengths are impossible by strict convexity. For case 10611 the five possible C lines match the [five exact representatives](README.md) up to sign. Their absolute dot products give the pentagon, excluding a cube.

[Replay only that last step](last_fourteen.py) with the [three quotient tables](quotients.txt) and [fourteen records](last-candidates.txt). The short test takes the list as input. The full stars run regenerates the list before checking it.

## 7. Why a finite test can exclude continuous choices

In the two-free-vector searches the positions have form $m+aX+bY$ with $m\in W$ and rational coefficients. The free vectors are actual generators of equal length in the applicable scale. [lift.hpp](check/lift.hpp) uses the eight scalars $(X_1,X_2,X_3,Y_1,Y_2,Y_3,Z,\rho)$, where $Z=X\cdot Y$ and $\rho=\|X\|^2=\|Y\|^2$. Every required dot product becomes a linear equation by the identity

$$
 (m+aX+bY)\cdot(n+cX+dY)=m\cdot n+
 (an+cm)\cdot X+(bn+dm)\cdot Y+(ad+bc)Z+(ac+bd)\rho .
$$

Try one sign for each line up to reversal and every allowed sign of the dot product. O requires three pairwise perpendicular lines. C requires four compatible lines and I six. Where T has not been prescribed by column counts, four lines with absolute inner products $p^2/2$ suffice as a necessary test, allowing extra solutions. Products and squared radii are multiplied by four when positions are doubled. Every genuine design supplies one such simultaneous branch.

* **Rank.** Some coordinate must be outside K by O. Thus a compatible full system has coefficient rank at most seven. Inconsistency or rank eight excludes a branch.
* **One scalar left.** At rank seven write the eight variables as affine functions of one scalar $w$. It must lie outside K. Substitution into $\|X\|^2=\rho$, $\|Y\|^2=\rho$, $X\cdot Y=Z$ gives three quadratics in $w$. The three monomials $1,w,w^2$ span at least two dimensions over K, so the three coefficient rows must have rank at most one. Test the minors. Lower ranks are allowed without requiring actual real solutions.
* **Slope test in §5.** For a moving I word the corresponding four variables are $U,\|U\|^2$ with $U=X+hY$ or $U=Y$. Here $\|U\|^2=(1+h^2)\rho+2hZ$ or $\rho$. Differences of inactive squared lengths and the selected products are linear consequences of the true lifted branch. A unique value for the four variables must respect the squared norm. Slope denominators and nonzero coefficients remain units since their integer numerators or denominators before ratios are bounded by 24.

The [driver](replay.py) verifies 24 distinct primes splitting $\phi^2-\phi-1$ with product above $10^{96}$. For each prime use the smaller positive root. This is a rank test, not an assumption that arbitrary real coordinates have residues.

For a hypothetical exact branch choose a nonzero maximal coefficient minor over K after clearing denominators. For rank zero use 1. The rows have Euclidean length below $2{,}000{,}000$ in both real embeddings. Here are concrete bounds to check that margin.

* For `line`, the cleared parameter columns have absolute sums at most 80 and denominator at most 20, by the generated-table checks. In `reduced` there are eight nonzero rows of entries of magnitude at most eight with denominator below 32. In `omission` the column sums are at most 24 and denominator at most six.
* For `fold` the absolute column sums are $(2,2,2,2,2,2,4,4,4)$. In the relation the fixed coefficients thus have magnitude at most four and the free coefficients at most eight. Clear by twice the magnitude of the eliminated free coefficient. Across a signed sum, each constant or $\phi$ coefficient is bounded by $2(8\cdot2+4\cdot4)=64$ and each free coefficient by $8\cdot4+8\cdot4=64$.
* Even allowing 200 in each rational block and free coefficient and denominators up to 32, each coordinate in either real embedding is bounded by 600 after clearing. In the linear identity the six coordinate coefficients are at most $2\cdot600\cdot200$ each, the last two at most $2\cdot200^2+4\cdot32^2$ each. A right-hand side for a prescribed product does not enter the coefficient minor.

By Hadamard the nonzero integer norm of the minor has absolute value at most $2{,}000{,}000^{14}<10^{96}$. At least one tested prime does not divide it. At that prime the **whole** true branch preserves rank. All larger augmented minors vanish identically, so the full system and every tested subsystem along it are consistent. For a rank-seven test the seven independent rows selected modulo the prime lift to independent rows over K. The affine substitution uses their invertible minor. The prohibited quadratic minors vanish over K and must still vanish after reduction. The same reasoning covers a unique four-variable slope solution. Therefore one prime would preserve the entire true branch. No branch survived any of the 24 primes.

The single-prime tests elsewhere have separate reasons. In §3 with two moving combinations the augmented rank itself is at most two over K, so all larger minors vanish with denominators cleared. In §§5–6 a determinant bound preserves the indicated rational bases. The programs use exact integer witnesses for numerical inverse proposals. The search does not approximate angles or sample possible real slopes.

## Conclusion and remaining work

The natural midpoint, the two-word case and the affine plane exhaust the possible centers. Together with the cited previous results they exclude nine. The [construction with twelve](../twelve/README.md) supplies the other bound. Independent review of the finite reductions and complete formalization are still welcome. Whether ten or eleven suffice without a fixed frame remains open.
