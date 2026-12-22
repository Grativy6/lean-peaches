# Why thirteen stands alone

[Guide](../README.md) · [Lean result](SixSwaps.lean) · [Proof map](../MAP.md)

## 1. Count the answers

Let $S(n)=\sum_{j=0}^6\binom nj$. Include the empty set. The reader must be able to distinguish each of these answers. Adding an overflow warning costs another bit exactly when a seventh change is possible and $S(n)$ is a power of two. This is the previously proved statement **power_iff**. It covers arbitrary fixed-width encoders and decoders.

At thirteen runs, complementing a subset pairs each legal choice with an illegal one. Hence $S(13)=2^{12}$. Explicitly,

$$1+13+78+286+715+1287+1716=4096.$$

To prove uniqueness, use Pascal's rule and the paired count from five swaps. Put

$$
P(X)=X^6-9X^5+55X^4-75X^3+304X^2+444X+720.
$$

Then $720S(n)=P(n)$. We must solve $P(n)=45\cdot2^e$ for $n>6$, where $e=b+4$ if $S(n)=2^b$.

## 2. Where the finite checks stop

For $n\ge18$, $n^6\le2P(n)$. This follows by grouping $n^5(n-18)$ and $n^3(110n-150)$ in $2P(n)-n^6$. There are three cases.

* For $e<20$ the inequality forces $n<32$. Checking those rows gives only 13 above the limit.
* For $20\le e<76$ it gives $n<65,536$. Section 3 forces one of **six** remainders modulo 65,536. In increasing order these are 11,939, 13,892, 30,501, 37,994, 40,838 and 61,453. Each is the only nonnegative candidate below the modulus in its class. None works.
* For $e\ge76$, the same argument fixes the low 72 bits of $n$ up to six choices. Sections 4–7 exclude all such solutions without a bound on $e$.

The first two checks use integer arithmetic. If a positive integer $m$ is a power of two, it equals $2^{\lfloor\log_2 m\rfloor}$. Lean tests this necessary equality using the integer logarithm of $P(n)/45$ at the candidate rows.

## 3. Six possible endings in binary

The [six seeds](Roots6.lean) are ordinary integers $s_i$ with the following properties, checked by substitution. The second row gives the exact power of two dividing the derivative.

| $s_i$ modulo 32 | 3 | 4 | 5 | 6 | 10 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $d_i=2^{v_2(P'(s_i))}$ | 4 | 4 | 16 | 8 | 8 | 16 |
| $s_i$ modulo 65,536 | 11,939 | 13,892 | 30,501 | 40,838 | 37,994 | 61,453 |

Each $P(s_i)$ is divisible by $2^{77}$. Checking the 512 classes modulo $2^9$ shows that a multiple of $2^9$ as output requires one of the six input classes modulo 32.

Write $P(n)-P(s)=(n-s)Q(n,s)$ with $Q$ an integer polynomial. If $n\equiv s_i\bmod 32$, then $Q(n,s_i)\equiv P'(s_i)\bmod 32$. This quotient consumes at most four factors of two. Consequently, for $5\le k\le72$,

$$
2^{k+4}\mid P(n)\quad\Longrightarrow\quad
n\equiv s_i\pmod {2^k}\ \text{for some }i .
$$

This gives both bounds used in Section 2.

We also need six actual roots $r_i$ of $P$ in the 2-adic integers, where compatible residues modulo every power of two describe a number. For each $i$, expand $P(s_i+2^{72}Z)/(2^{72}d_i)$. Its coefficients are integral, its constant is even and its linear coefficient is odd. Hensel's lemma at zero gives a root. Thus $r_i\equiv s_i\bmod 2^{72}$. Their different residues modulo 32 give six different roots, accounting for the entire monic sextic.

## 4. The information argument

For any integer polynomial $G$ define $N(G)$ as the resultant of $P$ and $G$. Because $P$ is monic, this is an integer equal to the product of the six evaluations of $G$ at the roots. We can compute that product over the complex numbers or over the 2-adic integers.

Call a polynomial *pure* here if its norm $N(G)$ is a power of two. The next argument works for any nine such polynomials $G_j$. Given nine nonnegative exponents $x_j$, form

$$U=\prod_jG_j^{x_j}.$$

At the six 2-adic roots write $U(r_i)=2^{s'_i}u_i$ with $u_i$ a unit. The integer $D=\sum_i s'_i$ satisfies $N(U)=2^D$.

There are three pairs of complex conjugate roots $a,\bar a,b,\bar b,c,\bar c$. Indeed, for real $x$,

$$
4P(x)=(2x^3-9x^2)^2+(10x^2-15x)^2+39x^4+(24x+37)^2+415x^2+1511>0.
$$

So $N(U)=(|U(a)|\,|U(b)|\,|U(c)|)^2$. Retain the following record.

* The six valuations $s'_i$.
* The six unit residues $u_i\bmod 2^{21}$.
* The integer parts of $\log_2|U(a)|$ and $\log_2|U(b)|$.

For exponents from 0 through $m-1$ there are $m^9$ input lists. The six valuation sums and two rounded logarithms have at most a constant times $m$ possibilities each, since before rounding they are linear in the exponents. The residues have a fixed finite range. Eventually $m^9$ exceeds the number of records, at most a constant times $m^8$. The [counting proof](Boxes6.lean) gives a sufficient $m$.

Two distinct lists must therefore give products $U,V$ with the same record. The important step is showing that the record forces their actual values at the six roots to agree.

## 5. Why agreement survives the compression

The two rounded logarithms and equality of norms place the magnitudes of $U$ and $V$ within a factor of two at the first two pairs and four at the last pair. For each integer $q$ from 0 through 6, consider

$$E_q=N(U+qV)-(1+q)^6 N(V).$$

On the 2-adic side, pull out $2^D$ from each norm. Matched residues give $2^{D+21}\mid E_q$. On the complex side each of the six factors of the first norm has magnitude at most ten times the matching factor of $V$. Thus

$$|E_q|\le(10^6+7^6)2^D=1,117,649\cdot2^D<2^{D+21}.$$

An integer divisible by more than its absolute value must be zero. Seven exact equalities now identify two polynomials of degree at most six. If $v_i$ are the units for $V$, then

$$\prod_i(u_i+T v_i)=(1+T)^6\prod_i v_i.$$

Set $T=-u_j/v_j$. The left side vanishes. The right side forces $T=-1$. This holds for every $j$, so $u_j=v_j$ and $U(r_j)=V(r_j)$ for all six roots. See [the interpolation proof](Force6.lean).

## 6. The nine polynomials a larger answer would give us

The [fixed data](Generators6.lean) give eight polynomials of degree at most five. For each of them Lean checks a partner $H_j$ with $G_jH_j=2^{d_j}$ modulo $P$. Taking norms shows that $N(G_j)$ divides $2^{6d_j}$. The norm is positive because of the conjugate pairs and the nonzero product. This proves purity. The first polynomial is just 2.

The ninth depends on the proposed solution. Write $n=t+15u$, $0\le t<15$. In the row for $t$, the constants $a,c,h$ are now **integers**, unrelated to the complex-root labels. Each of $P(a),P(c),P(h)$ is 45 times a power of two. The row provides an integer polynomial $G$ with the following identity at every root $z$ of $P$.

$$
((a-z)(c-z))^4 G(z) = 2^{26}(n-z)^4(h-z)^4.
$$

How is an identity for arbitrary $u$ checked? Each row has five integer coefficient vectors $B_0,\dots,B_4$. Use

$$G=B_0+uB_1+u^2 B_2+\frac{u^3-u}{3} B_3+u^4 B_4.$$

The only division depending on $u$ is exact because three consecutive integers contain a multiple of three. After clearing that 3, Lean checks all five coefficient identities in each row by integer arithmetic modulo the monic sextic. [Patch6](Patch6.lean) proves that these checks imply the identity for every integer $u$. No interpolation from sample inputs is assumed.

Taking the product at the six roots gives

$$
(P(a)P(c))^4 N(G)=2^{156}(P(n)P(h))^4.
$$

The factors of 45 cancel. The remaining exponent is $156+4(e+e_h)-4(e_a+e_c)$, nonnegative by the checked bound $e_a+e_c\le39$. Hence $G$ is pure too.

The fixed family was found with help from PARI/GP and the variable family was constructed using exact rational arithmetic. Their discovery is independent of why their equations hold. The subsequent proof uses the explicit integers and the checked equations alone.

## 7. Recover the lists and reach the contradiction

Choose the matching seed from Section 3 and the residue $t$ from Section 6. There are $6\cdot15=90$ cases. Ignore the matching root and inspect the nine polynomials at the other **five** roots.

Each branch supplies $5\cdot9=45$ readings. A reading writes a polynomial value as $2^v w$ with $w$ a unit, and records $v$ and a number $\ell$ such that

$$w^2\equiv25^\ell\pmod {2^{14}}.$$

The 72 available bits suffice since $v\le58$. The parameter $u$ is determined modulo $2^{72}$ because 15 is odd, and the division by three in Section 6 also preserves congruence at that precision. The [local proof](LocalCert6.lean) justifies these transformations.

Stack the five rows of valuations and five rows of $\ell$ values in a $10\times9$ matrix $A$. Equal products give equal sums of valuations. They also give equal products of squared units. The order of 25 modulo $2^{14}$ is $2^{11}$, so equal products imply

$$Ax\equiv Ay\pmod {2048}.$$

Each case has a $9\times10$ integer matrix $B$ whose entries satisfy

$$BA\equiv1024 I_9\pmod {2048}.$$

This recovers the parity of every coordinate. Remove the common low bits and halve the exponent lists. The valuation equalities persist. For the squared-unit products the reduced values now have equal squares. They are each 1 modulo four, so opposite signs are impossible. Thus the unit equalities persist as well.

Repeat on a decreasing bound for the exponents. Every bit agrees. The lists must be identical, contradicting Section 4. Lean checks all 4,050 readings and all 7,290 entries of the matrix products. The argument using those checks applies to **every exponent** in the tail.

## 8. Return to the promise

The only legal count above the six-run limit that fills a binary width occurs at thirteen. For $n\le6$ all $2^n$ subsets are legal and no violation is possible. At thirteen, a seventh changed run produces the one common overflow label, 4,096 in zero-based numbering. [The endpoint](Endpoint6.lean) proves the exact widths for all senders and receivers in the model.
