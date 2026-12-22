# Eight swaps and the seventeenth bit

[Guide](../README.md) · [Proof map](../MAP.md) · [Lean result](EightSwaps.lean) · [Binomial statement](Endpoint8.lean)

## 1. The easy direction and the hard direction

Write $S(n)=\sum_{j=0}^8\binom nj$. A sender must name each legal subset of swapped runs, including the empty subset. If an illegal subset exists, every illegal subset can share a single warning. By the earlier width theorem **power_iff**, a warning costs another bit precisely when $n>8$ and $S(n)$ is a power of two.

For $n=17$, the sizes of any subset and its complement add to 17. Exactly one size is at most eight. Therefore $S(17)=2^{16}=65,536$. This proves existence and explains why the seventeenth bit turns on.

To prove uniqueness, multiply the count by $8!=40,320=315\cdot2^7$. Define

$$P(X)=X^8-20X^7+210X^6-1064X^5+3969X^4-4340X^3+15980X^2+25584X+40320.$$

Pascal's rule gives $S(n+1)-S(n)=\sum_{j=0}^7\binom nj$. Using the earlier seven-swap identity for that difference, Lean proves $P(n)=40320S(n)$ by induction. The equation to solve for $n>8$ is

$$P(n)=315\cdot 2^e,\qquad e=b+7,\qquad S(n)=2^b.$$

At seventeen the exponent $e$ is 23. The proof separates small, middle and large exponents. The large case asks an information question. How many independent lists can give rise to one record? We show that a hypothetical larger solution would require two answers to that question that contradict each other.

## 2. Eight binary endings

In the 2-adic integers, a number is specified by compatible remainders modulo all powers of two. Write $v_2$ for the number of factors of two in a nonzero value. An element with $v_2=0$ is a unit and can be divided out.

The [eight integer seeds](Roots8.lean) satisfy $2^{109}\mid P(s_i)$ and $P'(s_i)\equiv16\pmod {32}$. These checks are direct integer substitutions. Here are their shorter endings.

| Index | Residue modulo 32 | Residue modulo 2²¹ |
| ---: | ---: | ---: |
| 0 | 8 | 1,832,968 |
| 1 | 17 | 524,305 |
| 2 | 2 | 291,106 |
| 3 | 3 | 1,664,835 |
| 4 | 4 | 700,036 |
| 5 | 5 | 1,056,517 |
| 6 | 6 | 1,336,838 |
| 7 | 7 | 982,023 |

Checking all 512 remainders proves that $512\mid P(n)$ forces $n$ to match a seed modulo 32. Let $Q(X,Y)$ be the polynomial with $(X-Y)Q(X,Y)=P(X)-P(Y)$. When $n\equiv s_i\pmod {32}$, $Q(n,s_i)$ is congruent to $P'(s_i)$ modulo 32 and thus contains exactly four factors of two. For $5\le k\le104$ we obtain the implication

$$2^{k+4}\mid P(n)\ \Longrightarrow\ n\equiv s_i\pmod{2^k}\quad\text{for some }i.$$

We also need actual roots. The polynomial $P(s_i+2^{104}Z)/2^{108}$ has integral coefficients, even constant term and odd linear term. Hensel's lemma at zero gives a 2-adic root and hence a root $r_i$ of $P$ matching $s_i$ modulo $2^{104}$. The different residues modulo 32 make the eight roots distinct. They account for the whole monic polynomial.

## 3. The first two ranges

For $n\ge40$, $n^8\le 2P(n)$. To see this, collect the first six terms of $2P(n)-n^8$ as

$$n^7(n-40)+n^5(420n-2128)+n^3(7938n-8680).$$

The remaining terms are positive. This gives two small arguments.

* If $e<25$, then $n<40$, since $630\cdot2^{24}<40^8$. Lean tests the forty rows directly, retaining only $n>8$. The power test uses the integer logarithm. Only seventeen passes.
* If $25\le e<108$, then $n<32768$, since $630\cdot2^{107}<32768^8$. But Section 2 with $k=21$ requires one of the eight endings in the table. Each is at least 32,768. No row can work.

For the rest assume $e\ge108$. Now $n\equiv s_i\bmod 2^{104}$. There is **no upper bound** on the exponent in the argument that follows.

## 4. Why twelve polynomials have to collide

For an integer polynomial $G$, define $N(G)$ as the resultant of $P$ and $G$. Since $P$ is monic, this is an integer equal to the product of $G$ evaluated at the eight roots. We can compute it over the complex numbers or the 2-adic integers. Call $G$ *pure* here if $N(G)$ is a power of two with nonnegative integer exponent.

All eight complex roots occur in four conjugate pairs. To check there is no real root, subtract these four squares from $P(x)$ for real $x$.

$$
(x^4-10x^3)^2,\quad
(10x^3-\tfrac{266}{5}x^2)^2,\quad
(30x^2-\tfrac{217}{3}x)^2,\quad
(100x+\tfrac{3198}{25})^2.
$$

The remainder has positive coefficients on $x^6,x^4,x^2$ and a positive constant. In particular $N(G)$ is nonnegative, and if $a,b,c,d$ represent the four complex pairs, it equals $(|G(a)G(b)G(c)G(d)|)^2$.

Given any twelve pure polynomials $G_j$, take $U=\prod_jG_j^{x_j}$, with each exponent independently chosen from $0,\ldots,m-1$. At $r_i$ write $U(r_i)=2^{s'_i}u_i$ with $u_i$ a unit. Then $N(U)=2^D$, where $D=\sum_i s'_i$.

Record only the following.

* All eight valuations $s'_i$.
* All eight unit residues $u_i\bmod 2^{33}$.
* The floors of the base-two logarithms of the magnitudes at $a,b,c$.

Eight valuations and three rounded logarithms have at most a constant times $m$ possible values each, since each is linear in the exponents before rounding. The unit residues have a fixed finite number of values. Thus a constant times $m^{11}$ bounds the number of records. There are $m^{12}$ lists. [Boxes8](Boxes8.lean) constructs a large enough box for distinct lists to share a record.

### Why a shared record forces equality of products

Call the two products $U,V$. Their norms agree. Their magnitudes at the first three complex pairs are within a factor of two of one another. The fourth pair is therefore within a factor of eight.

For each integer $q=0,\ldots,8$, consider

$$E_q=N(U+qV)-(1+q)^8N(V).$$

On the 2-adic side, factor out $2^D$ and use the matched unit residues. This gives $2^{D+33}\mid E_q$. On the complex side the triangle inequality gives

$$|E_q|\le (16^8+9^8)2^D<2^{D+33}.$$

Each integer $E_q$ is therefore zero. Interpolate the two polynomials of degree at most eight at these nine points. With $v_i$ the corresponding units for $V$, the identity is

$$\prod_i(u_i+T v_i)=(1+T)^8\prod_i v_i.$$

Substitute $T=-u_j/v_j$. The left side vanishes, and the right forces $T=-1$. Thus every $u_j=v_j$ and $U(r_j)=V(r_j)$ for every root. We have two different exponent lists whose products agree at all eight roots.

## 5. How the hypothetical solution supplies twelve pure polynomials

The [integer witnesses](witnesses.json) consist of eleven fixed pairs and 21 correction pairs. Lean checks products of integer polynomials by reducing modulo the monic $P$. All identities below hold at each root $z$ of $P$. The search that suggested the witnesses used PARI/GP. Its class-group and numerical results are not premises of the theorem.

For each fixed pair $G,Y$, the checked relation is $G(z)Y(z)=2^a$ for a specified exponent. Taking norms gives $N(G)N(Y)=2^{8a}$. Nonnegativity and integer divisibility establish purity. This supplies the first eleven columns.

The difficulty with the last column is the factor 315 in $P(n)$. We need to remove it inside a calculation with integer polynomials. Separate it into the three pairwise coprime factors 9, 5 and 7. For each such $m$ use a row indexed by $t=n\bmod m$. The row supplies polynomials $U_m,V_m$ and an exponent $d_m$ satisfying

$$U_m(z)V_m(z)=m2^{d_m},\qquad
(t-z)U_m(z)=mA_m(z),\qquad m\mid V_m(t).$$

The middle identity comes from a checked coefficient division modulo $P$. It transfers to $n$ by writing $n=t+mk$. We also need divisibility on the other side. Write $V_m(z)=V_m(t)+(z-t)B_m(z)$. Then $Q(n,z)V_m(z)$ is $m$ times an integer polynomial evaluated at $z$, because $z-t=(z-n)+mk$ and $(n-z)Q(n,z)=P(n)$ is divisible by $m$.

The three divisions combine using $-35+2\cdot63-2\cdot45=1$. Concretely, if an expression $F$ has the three forms $9A,5B,7C$ at the roots, then $315(-A+2B-2C)=F$. Apply this to the two products to get integer polynomials $G,Y$ with

$$
315G(z)=(n-z)U_9(z)U_5(z)U_7(z),
\qquad
315Y(z)=Q(n,z)V_9(z)V_5(z)V_7(z).
$$

Multiply. The right side is $315^2 2^{e+d_9+d_5+d_7}$. Cancelling the common nonzero factor gives another power-of-two partner identity. This produces the twelfth pure polynomial. See [Patch8](Patch8.lean) and [Combine8](Combine8.lean).

## 6. Why the same records determine all the exponents

Fix the matching ending $i$ from Section 2 and the residues of $n$ modulo 9, 5 and 7. There are $8\cdot9\cdot5\cdot7=2520$ cases. Ignore the matched root and use the other seven. There the difference $n-r_j$ retains a known nonzero part.

Write each evaluated factor as $2^v w$, with $w$ a unit. In addition to the valuation $v$ record an exponent $\ell$ satisfying

$$w^2\equiv25^\ell\pmod{2^{23}}.$$

The order of 25 modulo $2^{23}$ is $2^{20}$, checked by its powers at $2^{19}$ and $2^{20}$. The valuation and this exponent add when factors are multiplied, the latter modulo $2^{20}$. The [reading proof](Read8.lean) checks each input at precision 104. The valuations for these individual readings are at most 81, so at least 23 unit bits remain. Division by the odd constant 315 is valid at this precision.

Each of the twelve columns now has fourteen entries, seven valuations and seven exponents. We can reuse 312 readings across all cases. There are 88 for the fixed columns, 168 for the corrections and 56 for the differences divided by 315. The twelfth column is the sum of four readings at each root, using the product in Section 5.

If two products agree, the corresponding integer exponent lists satisfy $Ax\equiv Ay\pmod{2^{20}}$ for this $14\times12$ matrix $A$. For each of the eight choices of $i$, [the data](Data8.lean) give one $12\times14$ matrix $B$. The [checked products](Tables8.lean) have the following form modulo $2^{20}$.

$$
BA=\begin{pmatrix}4I_{11}&h\\0&\rho\end{pmatrix},
\qquad \rho\not\equiv0\pmod{2^{18}}.
$$

Only the last column depends on the three odd residues. The first eleven columns require 1,056 entry checks across the eight matrices. The bottom-right coefficient, called the pivot, is the sum of four precomputed terms. Lean checks its nonvanishing at the stated precision in every case.

The last equation implies $8\mid x_{12}-y_{12}$, since the pivot can supply at most seventeen of the twenty factors of two. Reducing each of the other equations modulo eight then gives $4(x_j-y_j)\equiv0\pmod8$. Every coordinate has the same parity in both lists.

Delete these common low bits and halve both lists. The equalities of valuations remain exact. For the products of squared units the reduced products have equal squares. Both are 1 modulo four, excluding opposite signs, so they are equal. The same argument applies again. [Induction on an upper bound for the exponents](Independent8.lean) now determines every bit and forces $x=y$.

This contradicts the distinct lists from Section 4. No exponent $e\ge108$ can work. Together with Section 3 this proves the classification for all natural numbers.

## 7. The second seventeen

[Depth8](Depth8.lean) proves an additional observation about this choice of matrices. At seventeen visible low bits, exactly three pivot cases still look like zero. Their seed ends in 17 modulo 32, and their remainders modulo 315 are 17, 122 and 227. At eighteen bits all three show 131,072. No case looks like zero anymore.

The minimum uniform low-bit precision for this particular nonzero test is therefore eighteen. Those three cases classify possible inputs to the large-solution argument. The argument rules out every one of them. A different certificate could need a different precision. The guarded message at seventeen runs has its own distinct minimum of seventeen bits.
