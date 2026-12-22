# Why the fourth limit stops at nine

[Result and replay](../README.md) · [Map into Lean](../MAP.md) · [Statement in standard binomial notation](Endpoint.lean)

Let $n$ count labeled runs and let four be the maximum number of changed runs. We count every subset of at most four distinct positions. The question is whether the smallest fixed-width report needs an extra bit to name a violation.

## 1. The exact target

A violation is possible only for $n>4$. In that range a warning costs another bit precisely when all binary labels of the original minimum width are used. Put

$$
S(n)=\sum_{j=0}^{4}\binom nj,\qquad
P(X)=X^4-2X^3+11X^2+14X+24.
$$

Pascal's rule gives $24S(n)=P(n)$. Thus a paid warning implies

$$
P(n)=3\cdot2^e,\qquad e=b+3,\quad S(n)=2^b.
$$

At nine we have $1+9+36+84+126=256$. A separate warning needs a 257th label. The real work is to show that the equation has no further solutions.

If $e<29$, then $P(n)\le 3\cdot2^{28}$. Since

$$
P(n)=n^2(n-1)^2+10n^2+14n+24,
$$

already $n=200$ is too large and the same inequality holds for every larger integer. The Lean kernel checks the remaining 200 integer possibilities. For each, if $P(n)/3$ is a power of two, its exponent is its integer base-two logarithm. Only nine passes with $n>4$. No estimate of a real logarithm enters this check.

The rest of the proof rules out **all** $e\ge29$.

## 2. The idea of the large-case proof

Use the four roots of $P$ to evaluate auxiliary polynomials. We will construct six integer polynomials. Consider products obtained by raising each to a freely chosen nonnegative integer exponent. We ask whether two different lists of exponents can make the same product at all four roots.

- A counting argument says **yes** for any six polynomials of the particular size type described below.
- The arithmetic imposed by a hypothetical large solution says **no** for our six polynomials.

This is the same information question as in the earlier experiments. The important step on the first side is proving that two matching compressed records really force the entire products to agree.

## 3. One integer seen in two ways

For a polynomial $G$ with integer coefficients let $N(G)$ be the resultant of $P$ and $G$. Because $P$ is monic, over any domain in which $P$ splits it satisfies

$$
N(G)=\prod_{i=0}^3 G(r_i).
$$

In particular $N(G)$ is an integer independent of which splitting we use. Call $G$ *pure* here if $N(G)$ is a nonnegative integral power of two. Products of pure polynomials stay pure.

**Complex roots.** For real $x$ the final quadratic $10x^2+14x+24$ in the decomposition above is strictly positive. Hence the roots come in two conjugate pairs $a,\bar a,b,\bar b$. It follows that

$$
|N(G)|=\bigl(|G(a)|\,|G(b)|\bigr)^2.
$$

**Roots in the 2-adic integers.** These integers retain compatible remainders modulo every power of two. For $i=0,1,2,3$, respectively, use

$$
s_i=53467076,\quad433247241,\quad401540690,\quad185486819.
$$

Direct substitution gives $s_i\equiv i\pmod4$, $2^{30}\mid P(s_i)$ and $P'(s_i)\equiv2\pmod4$. The shifted polynomial $P(s_i+2^{28}Z)/2^{29}$ has integer coefficients. Its constant term is even and its linear coefficient is odd. Hensel's lemma at zero gives a root, hence a root $r_i$ of $P$ congruent to $s_i$ modulo $2^{28}$. The four roots are distinct modulo four. They account for the entire quartic.

The source uses the notation $v_2(w)$ for the number of factors of two in a nonzero 2-adic value. An element of valuation zero is a unit, the analogue of an odd integer.

## 4. Why six pure polynomials must collide

Let $G_0,\ldots,G_5$ be pure and let $U=\prod_j G_j^{x_j}$. None of the factors vanishes at a root. Write

$$
U(r_i)=2^{s_i'} u_i
$$

with $u_i$ a unit. Record only the four nonnegative valuations $s_i'$, the four residues $u_i\bmod 2048$, and $\lfloor\log_2|U(a)|\rfloor$ at one complex root.

If each $x_j$ ranges from 0 to $m-1$, there are $m^6$ exponent lists. Each valuation is a linear sum with fixed coefficients. The logarithm before rounding is also a linear sum, possibly with negative terms. Each of these five entries therefore has at most a constant times $m$ possible values. The unit residues take only a fixed finite number of values. For large enough $m$ there must be distinct exponent lists with the same record. [Boxes.lean](Boxes.lean) constructs a sufficient box size and checks this comparison.

Let $U,V$ be the products so obtained and $D=\sum_i s_i'$. Purity and the valuation of the resultant imply $N(U)=N(V)=2^D$. The logarithmic entry puts the magnitudes at $a$ within a factor of two of each other. The equal norms then give the same bound at $b$.

For each $c\in\{0,1,2,3,4\}$ consider the integer

$$
E_c=N(U+cV)-(1+c)^4 N(V).
$$

At the four 2-adic roots we can factor out $2^D$. The remaining factors of $U$ and $V$ agree modulo 2048. Thus $2048\cdot2^D$ divides $E_c$.

At the complex roots the triangle inequality gives $|N(U+cV)|\le6^4\cdot2^D$. We obtain

$$
|E_c|\le (6^4+5^4)2^D=1921\cdot2^D < 2048\cdot2^D.
$$

So every $E_c$ is zero. This is why the compressed record is enough.

Let the units of $V$ be $v_i$. Divide the five equalities by $2^D$ and interpolate. Two polynomials of degree at most four agreeing at five distinct points give the identity

$$
\prod_i(u_i+T v_i)=(1+T)^4\prod_i v_i .
$$

Setting $T=-u_j/v_j$ kills the left side. As each $v_i$ is a unit, $T=-1$. Hence $u_j=v_j$ for every $j$ and $U(r_j)=V(r_j)$, as claimed.

## 5. Six polynomials forced by a large solution

Suppose now $P(n)=3\cdot2^e$ with $e\ge29$. Choose $i=n\bmod4$ and $j=n\bmod3$. Write $Q(X,Y)$ for the polynomial quotient in $P(X)-P(Y)=(X-Y)Q(X,Y)$. Because $n\equiv s_i\bmod4$,

$$
Q(n,s_i)\equiv P'(s_i)\equiv2\pmod4.
$$

Both quartic values are divisible by $2^{29}$. The quotient contributes exactly one factor of two, forcing $n\equiv s_i\pmod{2^{28}}$. Thus the twelve choices of $(i,j)$ cover the infinite tail.

For $y\equiv t\bmod3$ define the integer polynomial

$$
G_{y,t}(X)=P(t)/3+((y-t)/3)Q(t,X).
$$

We use $t$ among 0, 1 and 2, for which $P(t)=3\cdot2^d$ with $d=3,4,5$ respectively. If $P(y)=3\cdot2^h$, then at each root $r$,

$$
G_{y,t}(r)(t-r)=2^d(y-r).
$$

Taking the product over the four roots gives $N(G_{y,t})=2^{3d+h}$. This explains both the division by three and the power-of-two condition.

Our six polynomials, in column order, are

$$
G_{-1,2},\quad G_{3,0},\quad G_{4,1},\quad G_{9,0},\quad G_{n,j},\quad 2.
$$

The first four use $P(-1),P(3),P(4),P(9)$ with exponents 3, 6, 7 and 11. The fifth uses the assumed solution. The last has norm $2^4$. All six are pure, so Section 4 applies.

## 6. Why the same six cannot collide

Inspect only the three roots with index different from $i$. For each of these three roots and six polynomials, write the value as $2^v u$ with $u$ a unit. The certificate supplies $v$, an odd representative of $u$ modulo $2^{14}$, and a number $\ell$ satisfying

$$
u^2 \equiv 25^\ell \pmod {2^{14}} .
$$

The samples are determined by the known remainders of $n$ and the roots. Division by three in the polynomial is accounted for by also fixing $n\bmod3$. All checked valuations are at most 14, so 28 bits are sufficient to recover 14 bits of the unit after removing the factor $2^v$.

Form a six-by-six matrix $A$ with the three valuation rows followed by the three $\ell$ rows. The order of 25 modulo $2^{14}$ is $2^{11}=2048$, proved by checking its powers at 1024 and 2048 and applying the prime-power order criterion.

A collision would make the sums of valuations equal. Squaring the unit products and reducing modulo $2^{14}$ would also make the sums of the exponents $\ell$ equal modulo 2048. Thus for the two exponent vectors $x,y$ we would have

$$
Ax\equiv Ay\pmod {2048}.
$$

For each of the twelve branches [Tables.lean](Tables.lean) checks an integer matrix $B$ with

$$
BA\equiv1024 I\pmod {2048}.
$$

This equation is deliberately weaker than invertibility. It proves that $x$ and $y$ have the same parity in each coordinate.

Remove each common low bit and halve both exponent lists. The valuation equalities persist. For the squared unit products, cancellation gives equality of squares. The remaining products are themselves squares of units, hence 1 modulo four. They cannot be negatives of each other. The equalities therefore persist at the next scale. Repeating, or inducting on a common bound on the exponents, shows that every binary digit agrees. Thus $x=y$.

This contradicts the distinct lists from Section 4. No solution with $e\ge29$ is possible.

## 7. What the conclusion means

Combining the large exclusion with the small check proves

$$
4<n \quad\text{and}\quad \sum_{j=0}^{4}\binom nj=2^b\text{ for some }b
\quad\Longleftrightarrow\quad n=9.
$$

Without the restriction $4<n$ the complete list is $0,1,2,3,4,9$. At the first five counts there is no possible fifth swap. The exact cost at nine is eight bits for the promise and nine bits when a violation must be reported.

This result concerns the counting problem alone. No existence or nonexistence theorem about perfect codes is used.
