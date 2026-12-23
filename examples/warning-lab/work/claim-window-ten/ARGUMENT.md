# Why the warning costs a bit only at twenty-one

[Quick start](README.md) · [Classification](TenSwaps.lean) · [Standard binomial statement](Endpoint10.lean) · [Source map](MAP.md)

## 1. What we have to count

For $n$ labeled runs let $S(n)=\sum_{j=0}^{10}\binom nj$ count the legal subsets, including no changes. A fixed-width message needs a new bit for one additional answer exactly when all the existing labels are already used. The earlier Lean theorem **power_iff** states this as $n>10$ and $S(n)=2^b$ for some natural $b$. The strict inequality is essential. If $n\le10$ no violation can occur.

At $n=21$ pair each subset with its complement. The sizes add to 21. Exactly one of them is at most ten. We get half the subsets and hence exactly $2^{20}$ legal answers.

$$1+21+210+1330+5985+20349+54264+116280+203490+293930+352716=1048576.$$

To exclude other run counts, multiply by $10!=3628800=14175\cdot2^8$. Counting marked subsets gives $(j+1)\binom n{j+1}=(n-j)\binom nj$. This recurrence, with integer subtraction, gives $10!S(n)=P(n)$, where

$$
\begin{aligned}
P(X)={}&X^{10}-35X^9+600X^8-5790X^7+36813X^6-140595X^5\\
      &+408050X^4-382060X^3+1368936X^2+2342880X+3628800.
\end{aligned}
$$

Thus we have to solve $P(n)=14175\cdot 2^e$ with $e=b+8$. At 21 this exponent is 28.

Here is the plan for arbitrarily large $e$. Fifteen independently chosen exponents will give us more lists than a certain record can distinguish. We prove that identical records force identical products. Then a hypothetical solution will supply fifteen particular factors whose products recover the entire list. This contradicts the first result. The work lies in making both claims refer to exactly the same products.

## 2. Ten endings in binary

The [seed table](Roots10.lean) gives ten integers $s_i$ with $2^{105}\mid P(s_i)$. Let $v_2$ count factors of two. The derivative at a seed contains five, six or eight factors of two.

| Index | Seed modulo 512 | Seed modulo 2³² | Derivative valuation |
| ---: | ---: | ---: | ---: |
| 0 | 7 | 3,848,104,967 | 5 |
| 1 | 8 | 960,698,376 | 5 |
| 2 | 9 | 3,468,691,465 | 6 |
| 3 | 10 | 542,661,642 | 8 |
| 4 | 21 | 244,318,229 | 8 |
| 5 | 195 | 3,985,308,867 | 5 |
| 6 | 250 | 3,343,878,906 | 8 |
| 7 | 262 | 3,404,645,126 | 6 |
| 8 | 388 | 1,571,035,012 | 5 |
| 9 | 421 | 105,493,925 | 8 |

Write $P(n)-P(t)=(n-t)Q(n,t)$ using an integer polynomial $Q$. For $n\equiv t\pmod{512}$ we have $Q(n,t)\equiv P'(t)\pmod{512}$. In particular if $2^{17}\mid P(n)$ and $t=n\bmod512$, each of the following tests must hold.

* If $32\mid P'(t)$ then $16384\mid P(t)$.
* If $64\mid P'(t)$ then $32768\mid P(t)$.
* If $256\mid P'(t)$ then $131072\mid P(t)$.

Lean checks the implications on all 512 possible values of $t$. Only the ten listed endings survive. For the corresponding seed, $Q(n,s_i)$ has the same valuation as $P'(s_i)$, at most eight. Taking the difference of $P(n)$ and $P(s_i)$ proves [the matching rule](Matches10.lean) for $9\le k\le96$.

$$2^{k+8}\mid P(n)\quad\Longrightarrow\quad n\equiv s_i\pmod {2^k}\quad\text{for some }i.$$

We also need actual roots in the 2-adic integers, where a number is described by its compatible remainders modulo every power of two. With $d_i=2^{v_2(P'(s_i))}$, expand $P(s_i+2^{96}Z)/(2^{96}d_i)$. This has integer coefficients, even constant term and odd linear coefficient. Hensel's lemma at zero supplies a root. Consequently $P$ has roots $r_i$ agreeing with $s_i$ modulo $2^{96}$. They are distinct modulo 512 and account for the entire monic polynomial.

## 3. Small and middle exponents

For $n\ge70$, $n^{10}\le2P(n)$. In the difference $2P(n)-n^{10}$ the first eight terms group as

$$n^9(n-70)+n^7(1200n-11580)+n^5(73626n-281190)+n^3(816100n-764120).$$

The remaining terms are positive. This gives two quick exclusions.

* If $e<40$, then $n<70$ since $28350\cdot2^{39}<70^{10}$. Lean uses the integer base-two logarithm to test the power condition in these seventy rows. Above the limit, only 21 passes.
* If $40\le e<104$, then $n<4096$ since $28350\cdot2^{103}<4096^{10}$. The matching rule with $k=32$ requires one of the ten entries in the third column. Even the smallest exceeds 4096.

For the rest, assume $e\ge104$. The matching rule fixes $n$ modulo $2^{96}$ up to ten possibilities. No upper bound on $e$ is used below.

## 4. Why using fractions is legitimate

We do arithmetic with polynomials evaluated at roots of $P$. The new coordinates are the ten expressions

$$B_j(X)=\frac{\prod_{h=0}^{j-1}(X-h)}{3^{\lfloor j/3\rfloor}5^{\lfloor j/5\rfloor}},\qquad 0\le j\le9.$$

Use the empty product 1. The denominators divide 135. Both the complex numbers and 2-adic integers allow division by 135. We use only integer combinations of the ten expressions. [Order10](Order10.lean) checks all 100 products $B_i B_j$ by clearing denominators and reducing with the monic equation $P(X)=0$. At the roots each product is again an integer combination. This is the closure fact the proof needs.

For such a combination $G$, let $A=135G$ be its integer numerator polynomial. Its resultant with $P$ is an integer $M(G)$ equal to the product of $A$ over all ten roots, in either interpretation. We want to use the product of $G$ itself. This requires proving that $B=135^{10}$ divides $M(G)$.

Closure gives $M(G)M(H)=B M(GH)$. Iterating gives $B^t\mid M(G)^{t+1}$ for every $t\ge0$. Write $|M(G)|=gu$, $B=gv$ with $g$ the greatest common divisor. Cancellation gives $v^t\mid g u^{t+1}$, hence $v^t\mid g$ by coprimality. If $v\ge2$, choose $t=g$ and use $2^g>g$, a contradiction. Thus $v=1$.

Consequently [the normalized norm](Norm10.lean) $N(G)=M(G)/135^{10}$ is an integer, exactly the product of the ten root evaluations. This argument avoids assuming any outside calculation of an integral basis.

## 5. Why two different lists must agree

The polynomial has no real root. [Arch10](Arch10.lean) proves positivity in three ranges. For nonpositive $x$, the negative odd-degree coefficients help, and the quadratic, linear and constant terms together are positive. For $0\le x\le2$ pair each negative odd term with the next lower even term. For $x\ge2$ put $y=x-2$. The leading five terms are $y^{10}-15y^9+150y^8-270y^7+2793y^6$. Subtract $(y^5-15y^4/2)^2+(9y^4-15y^3)^2$ and the remaining nonzero coefficients are positive.

Thus the complex roots come in five conjugate pairs. The norm is nonnegative and equals the square of the product of the five representative magnitudes. Call a factor pure if its norm is a power of two with nonnegative integer exponent.

Take fifteen pure factors. Choose their exponents independently from $0,\dots,m-1$ and form a product $U$. At the ten 2-adic roots write $U(r_i)=2^{a_i}u_i$, with $u_i$ a unit, and put $D=\sum_i a_i$. Then $N(U)=2^D$. Record only

* the ten valuations $a_i$,
* the ten unit residues $u_i\bmod2^{49}$,
* the integer parts of the base-two logarithms of the magnitudes at four representative complex roots.

The first and third groups have just fourteen entries that grow with $m$. Before rounding, each is a linear sum in the exponents. The residues have a fixed finite range. The [counting proof](Boxes10.lean) supplies a box size where the $m^{15}$ lists outnumber the records, bounded by a constant times $m^{14}$.

Two different lists now have products $U,V$ with the same record. Their norms agree. Their magnitudes at the first four complex pairs are within a factor of two. The last pair is therefore within a factor of sixteen.

For each integer $q=0,\ldots,10$ form the integer

$$E_q=N(U+qV)-(1+q)^{10}N(V).$$

On the 2-adic side we can factor out $2^D$. The unit residues then give $2^{D+49}\mid E_q$. On the complex side the triangle inequality yields

$$|E_q|\le(26^{10}+11^{10})2^D<2^{D+49}.$$

Hence each $E_q$ is zero. Eleven exact evaluations determine a polynomial of degree at most ten. Denoting the units for $V$ by $v_i$, [interpolation](Force10.lean) gives

$$\prod_i(u_i+T v_i)=(1+T)^{10}\prod_i v_i.$$

Set $T=-u_j/v_j$. The left side vanishes. The right forces $T=-1$, hence $u_j=v_j$. The products agree at all ten 2-adic roots.

## 6. How a hypothetical large solution produces the fifteen factors

[The witnesses](witnesses.json) consist of fourteen fixed pairs and 21 correction pairs. The fixed identities have the form $G(z)Y(z)=2^d$ at each root. Taking norms gives $N(G)N(Y)=2^{10d}$. With both norms nonnegative integers, each is a power of two. This supplies fourteen pure factors.

The proposed solution $P(n)=14175\cdot 2^e$ supplies the last one. It takes some care to remove $14175=81\cdot25\cdot7$ from the calculation with integer coordinates.

For each modulus $m=81,25,7$ we use a correction pair $(U_m,V_m)$ chosen by the residue of $n$ modulo 9, 5 or 7, respectively. That gives $9+5+7=21$ pairs. For each pair Lean checks $U_m(z)V_m(z)=m2^{d_m}$ at every root. The stronger divisibility tests use the full residue $t=n\bmod m$. Lean checks all $81+25+7=113$ adjustments of the form

$$(t-z)U_m(z)=mA_m(z),\qquad Q(t,z)V_m(z)=mB_m(z).$$

These identities transfer to $n$ because $n-t$ and all coefficients of $Q(n,X)-Q(t,X)$ are multiples of $m$. [Patch10](Patch10.lean) proves the transfer, including that the integer polynomials involved can be expressed in our coordinates.

Combine the divisions using $25\cdot175+3\cdot567-3\cdot2025=1$. Explicitly, if $F=81A=25B=7C$ at the roots, then $14175(25A+3B-3C)=F$. Applying this twice gives two elements $G,Y$ with

$$14175G(z)=(n-z)U_{81}(z)U_{25}(z)U_7(z),$$
$$14175Y(z)=Q(n,z)V_{81}(z)V_{25}(z)V_7(z).$$

Multiply the two identities. The first two factors on the right give $P(n)$, since $P(z)=0$. The three partner identities supply the other factor of 14,175. Cancelling $14175^2$ leaves the power-of-two identity

$$G(z)Y(z)=2^{e+d_{81}+d_{25}+d_7}.$$

Thus $G$ is pure. The original search for the witnesses used PARI/GP. Only the explicit integer data and their checked identities are required by [the construction](Combine10.lean).

## 7. Recovering every bit of both lists

Fix the matching seed $i$ and the three small residues modulo 9, 5 and 7. There are $10\cdot9\cdot5\cdot7=3150$ combinations. Set aside the matching root $r_i$ and use the other nine roots. No unknown high-precision value of $n-r_i$ is required.

For each contributing value $2^a w$ with unit $w$, record its valuation $a$ and an exponent $\ell$ satisfying

$$w^2\equiv25^\ell\pmod{2^{18}}.$$

The order of 25 modulo $2^{18}$ is $2^{15}$. The proof checks this with the powers at $2^{14}$ and $2^{15}$. The exponent readings therefore add modulo $2^{15}$ when values are multiplied. The valuation readings add exactly.

The [440 individual readings](Checks10.lean) consist of 140 for fixed factors, 210 for corrections and 90 for the differences divided by 14,175. The last factor is a product of four of these at each of the nine roots. Its readings are obtained by addition. For individual readings, $a\le78$, so 96 binary digits suffice to recover 18 after removing the powers of two. The denominators 135 and 14,175 are odd and invertible at this precision.

Stacking valuations and exponents gives an $18\times15$ matrix $A$. Equal products from the two lists $x,y$ of Section 5 imply $Ax\equiv Ay\pmod{2^{15}}$. For each choice of matching root, [the proof](Tables10.lean) supplies a $15\times18$ matrix $B$ such that

$$BA\equiv \begin{pmatrix}I_{14}&h\\0&\rho\end{pmatrix}
\pmod{2^{15}},\qquad \rho\not\equiv0\pmod{2^{15}}.$$

The first fourteen columns of this product require $10\cdot15\cdot14=2100$ checked entries. The last coefficient, called the pivot, is a sum of four recorded terms. All 3,150 cases pass the nonzero check.

The last equation implies that $x_{15}-y_{15}$ is even. The pivot can contribute at most fourteen of the fifteen factors of two. Reducing the other fourteen equations modulo two now shows that every pair of corresponding exponents has the same parity.

Remove their shared low bits and halve the exponents. The valuation equalities persist. For the products of squared units, cancellation gives equality of squares. Each remaining product is 1 modulo four, so they cannot be negatives of one another. The unit product equalities also persist. [Induction on a bound for the exponents](Independent10.lean) recovers every bit and forces $x=y$.

This contradicts the distinct lists from Section 5. It rules out every $e\ge104$. Together with Section 3 it proves that twenty-one is the only possible run count above ten.

## 8. The last case to clear

With only the lowest fourteen bits of the supplied pivot, one of the 3,150 cases still reads zero. It has seed index 4, hence remainder 21 modulo 512. The other remainders are 3 modulo 9, 1 modulo 5 and 0 modulo 7. Together these mean remainder 21 modulo 315.

The fifteenth low bit exposes the value 16,384. [Depth10](Depth10.lean) proves that fifteen bits are necessary and sufficient for this particular uniform low-bit test. The case describes a whole remainder class in a hypothetical large solution. The actual winner $n=21$ has $e=28$ and was already found in the small calculation.

That is why two different widths appear in the experiment. Fifteen bits suffice to see every pivot in the proof as nonzero. Twenty-one bits are necessary to deliver the guarded message when there are twenty-one runs.
