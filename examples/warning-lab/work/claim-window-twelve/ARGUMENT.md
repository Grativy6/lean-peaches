# Why the warning costs one bit exactly at 25 runs

[Try the reader](index.html) · [What the model assumes](README.md) · [Lean source map](MAP.md)

## 1. Why 25 works

Let $n$ be the number of labeled runs. Each run contributes a single yes or no. The receiver has to identify the exact subset of changes whenever at most twelve runs changed. All larger subsets share one warning. The number of legal replies is

$$S(n)=\sum_{j=0}^{12}\binom{n}{j}.$$

An extra reply increases the minimum fixed width exactly when all bit strings of the old width are already occupied. The warning must also be possible, so $n>12$. These are the two conditions of **power_iff**.

Pair each subset of 25 positions with its complement. Exactly one member has size at most twelve. So the legal answers take half of all $2^{25}$ labels, exactly $2^{24}=16{,}777{,}216$. There is no spare 24-bit label. One more answer needs 25 bits.

Why could this never happen again? We turn any hypothetical later hit into a way to reconstruct eighteen independent exponents from a record that provably loses information about them. That contradiction will cover infinitely many run counts.

## 2. The exact equation

The [counting proof](TwelveSwaps.lean) uses $(j+1)\binom{n}{j+1}=(n-j)\binom{n}{j}$ with integer subtraction. Multiplying by $12!=479001600$ gives the monic polynomial $P(n)=12!S(n)$.

$$
\begin{aligned}
P(X)={}&X^{12}-54X^{11}+1397X^{10}-21450X^9+218823X^8\\
&-1508562X^7+7374191X^6-23551110X^5+58206676X^4\\
&-48306984X^3+173699712X^2+312888960X+479001600.
\end{aligned}
$$

If $S(n)=2^b$ then $P(n)=467775\cdot2^e$ with $e=b+10$. At 25, $e=34$. The three ranges of exponents are $e<50$, $50\le e<425$ and $e\ge425$.

## 3. Twelve possible endings

The [seed table](Roots12.lean) gives twelve integers $s_i$ for which $2^{426}$ divides $P(s_i)$. The last column counts the factors of two in the derivative $P'(s_i)$.

| Index | Seed modulo 1024 | Seed modulo 2⁴¹ | Derivative valuation |
| ---: | ---: | ---: | ---: |
| 0 | 7 | 1,609,209,496,583 | 7 |
| 1 | 8 | 1,929,757,362,184 | 7 |
| 2 | 9 | 1,113,159,451,657 | 9 |
| 3 | 10 | 651,669,082,122 | 8 |
| 4 | 11 | 1,460,779,622,411 | 8 |
| 5 | 12 | 1,455,847,718,924 | 8 |
| 6 | 25 | 1,452,604,915,737 | 9 |
| 7 | 35 | 1,211,430,851,619 | 8 |
| 8 | 68 | 734,717,586,500 | 8 |
| 9 | 114 | 997,548,807,282 | 8 |
| 10 | 261 | 579,326,328,069 | 7 |
| 11 | 518 | 2,197,111,565,830 | 7 |

Write $P(x)-P(y)=(x-y)Q(x,y)$ using the polynomial divided difference. In particular $Q(y,y)=P'(y)$. If $2^{19}\mid P(n)$ and $t=n\bmod1024$, then for $d=128,256,512$ we have

$$d\mid P'(t)\quad\Longrightarrow\quad 1024d\mid P(t).$$

Indeed $Q(n,t)\equiv P'(t)\pmod{1024}$. Thus $1024d$ divides both $P(n)$ and $P(n)-P(t)$ when the premise holds. Lean checks the three implications on all 1,024 possible remainders. Each survivor matches a row of the table.

For the matching row, $Q(n,s_i)$ has the same valuation as $P'(s_i)$, at most nine. Apply the divided difference again to obtain [the rule](Matches12.lean) for $10\le k\le416$.

$$2^{k+9}\mid P(n)\ \Longrightarrow\ n\equiv s_i\pmod{2^k}\text{ for some }i.$$

These seeds also give actual roots $r_i$ in the 2-adic integers. Put $d_i=2^{v_2(P'(s_i))}$. Expand $P(s_i+2^{416}Z)/(2^{416}d_i)$. The coefficients are integers, the constant is even and the linear coefficient is odd. Hensel's lemma at zero gives a root, so $r_i\equiv s_i\pmod{2^{416}}$. Their distinct endings modulo 1,024 make them twelve distinct roots. The degree and leading coefficient now force the complete factorization.

## 4. The first two ranges

For $n\ge108$ the inequality $n^{12}\le2P(n)$ follows by grouping the leading terms of $2P(n)-n^{12}$ as

$$
\begin{aligned}
&n^{11}(n-108)+n^9(2794n-42900)+n^7(437646n-3017124)\\
&\qquad+n^5(14748382n-47102220)+n^3(116413352n-96613968).
\end{aligned}
$$

Each term is nonnegative and the remaining coefficients are positive.

* For $e<50$, $935550\cdot2^{49}<108^{12}$ forces $n<108$. Lean checks the power condition by the integer base-two logarithm on this range. Above twelve, only 25 works.
* For $50\le e<425$, $935550\cdot2^{424}<(2^{37})^{12}$ forces $n<2^{37}$. Apply the matching rule with $k=41$. The smallest possible ending in the third column is 579,326,328,069. Even that is greater than $2^{37}=137{,}438{,}953{,}472$.

For everything that follows assume $e\ge425$. This time $k=416$ applies. There is no upper bound on $e$.

## 5. An integer norm

The [coordinate table](BasisData12.lean) gives twelve polynomials divided by 135. Use their integer linear combinations at the roots of $P$. Both complex numbers and 2-adic integers admit division by 135. The first two coordinates represent $1$ and $X$.

Here is a way to reproduce the table. Start with $F_j=\prod_{h=0}^{j-1}(X-h)$ and $d=3^{\lfloor j/3\rfloor}$ for $0\le j<12$. For $j<7$ take $F_j/d$. For $j\ge7$ add $d$ times a polynomial with coefficients in $\{-2,-1,0,1,2\}$ to $F_j$ so the new numerator is congruent to $X^{j-7}(X^5-X)(X^2+X+2)$ modulo 5. Divide by $5d$. The [generator](certificates.py) supplies the table. [Lean](Order12.lean) checks the integer identities for all 144 products after reduction modulo $P$, proving closure.

For an element $G$, the resultant $M(G)$ of $P$ and $135G$ is an integer. In either interpretation it is the product of the numerator over the twelve roots, counted with multiplicity. Set $B=135^{12}$. Closure gives $M(G)M(H)=B M(GH)$ and hence $B^t\mid M(G)^{t+1}$ for every natural $t$.

Write $|M(G)|=gu$ and $B=gv$ with $g$ the gcd. Then $v^t\mid gu^{t+1}$, hence $v^t\mid g$. If $v\ge2$, taking $t=g$ contradicts $2^g>g$. So $B\mid M(G)$. The [normalized norm](Norm12.lean) $N(G)=M(G)/B$ is an integer and is exactly the product of all twelve evaluations. No outside claim that the basis is maximal, or that a number field has a particular class number, is needed.

## 6. Why different exponent lists must collide

[Arch12](Arch12.lean) proves $P$ has no real root. For $x<0$ complete the square in the quadratic, linear and constant terms. The higher terms are nonnegative. For $0\le x\le2$ group each negative odd term with the next lower even term. For $x\ge2$ put $y=x-2$ and subtract the three squares

$$(y^6-15y^5)^2+(15y^5-121y^4)^2+(70y^4-\tfrac{14850}{140}y^3)^2$$

from $P(y+2)$. The remainder has nonnegative coefficients and a positive constant. The complex roots therefore come in six conjugate pairs. The norm is the square of the product of six representative magnitudes and is nonnegative.

Call an element pure if its norm is $2^d$ for some natural $d$. Fix eighteen pure elements. Give each an exponent in $\{0,\dots,m-1\}$ and multiply the indicated powers to get $U$. At each 2-adic root write $U(r_i)=2^{a_i}u_i$ with $u_i$ a unit. The norm is $2^D$ with $D=\sum_i a_i$. Record

* the twelve valuations $a_i$,
* the twelve unit residues modulo $2^{68}$,
* the integer parts of the base-two logarithms of the magnitudes at five representative complex roots.

There are **seventeen entries whose ranges grow with $m$**. Each is a linear sum in the exponents, rounded down in the logarithmic case. The unit residues have fixed finite range. The [pigeonhole argument](Boxes12.lean) bounds the records by a constant times $m^{17}$, while the lists number $m^{18}$. For some $m$, two distinct lists must have products $U,V$ with the same record.

Those products have the same norm. Their magnitudes at each of the first five representative roots agree within a factor of two. The sixth ratio is therefore at most $2^5=32$ in either direction. For $q=0,\ldots,12$ consider

$$E_q=N(U+qV)-(1+q)^{12}N(V).$$

The valuations and unit residues imply $2^{D+68}\mid E_q$. Over the complex numbers the triangle inequality gives

$$|E_q|\le(44^{12}+13^{12})2^D<2^{D+68}.$$

So $E_q=0$ at all thirteen inputs. Write $v_i$ for the units of $V$. After cancelling $2^D$, [polynomial interpolation](Force12.lean) gives

$$\prod_i(u_i+Tv_i)=(1+T)^{12}\prod_i v_i.$$

Set $T=-u_j/v_j$. The left side vanishes. Every $v_i$ is a unit, so $T=-1$, hence $u_j=v_j$. The products agree at every 2-adic root. This is the [collision](Depend12.lean) our hypothetical solution must contradict.

## 7. The hypothetical eighteenth element

For each of seventeen fixed pairs $(G,Y)$ the [explicit data](witnesses.json) give $G(z)Y(z)=2^d$ at every root. Taking norms gives $N(G)N(Y)=2^{12d}$. Both norms are nonnegative integers, so $G$ is pure.

To obtain the last element from $P(n)=467775\cdot2^e$, use $467775=243\cdot25\cdot7\cdot11$. Each modulus $m$ uses a pair $(U_m,V_m)$ chosen by the indicated small remainder.

| Full modulus $m$ | Choose the pair using | Pairs | Full remainders checked |
| ---: | --- | ---: | ---: |
| 243 | $n\bmod9$ | 9 | 243 |
| 25 | $n\bmod5$ | 5 | 25 |
| 7 | $n\bmod7$ | 7 | 7 |
| 11 | $n\bmod11$ | 11 | 11 |

For each selected pair Lean checks $U_m(z)V_m(z)=m2^{d_m}$. For every full remainder $t=n\bmod m$, Lean checks the 286 adjustments

$$(t-z)U_m(z)=mA_m(z),\qquad Q(t,z)V_m(z)=mB_m(z).$$

They transfer to $n$ because $n-t$ and all coefficients of $Q(n,X)-Q(t,X)$ are multiples of $m$. [Patch12](Patch12.lean) proves this inside the chosen coordinates.

To combine the divisions, multiply each quotient by the other three factors. For a common numerator $F=243A=25B=7C=11H$ the identity

$$179\cdot1925-9\cdot18711-2\cdot66825-42525=1$$

gives $467775(179A-9B-2C-H)=F$. Applying it twice yields elements $G,Y$ with

$$467775G(z)=(n-z)\prod_m U_m(z),\qquad 467775Y(z)=Q(n,z)\prod_m V_m(z).$$

In the product the first two factors give $P(n)-P(z)=P(n)$. The correction pairs supply the other copy of 467775. Cancelling $467775^2$ leaves $G(z)Y(z)=2^{e+\sum_m d_m}$. Thus [the eighteenth element](Combine12.lean) is pure too. PARI/GP helped find the witnesses. Lean uses only checked identities on the supplied coordinates.

## 8. Why the same products would determine both lists

Fix the matching seed $i$. Use the other eleven roots only. This avoids needing an arbitrarily precise value of $n-r_i$. The small remainders leave $12\cdot9\cdot5\cdot7\cdot11=41{,}580$ combinations.

For a value $2^a w$ with $w$ a unit, take its valuation $a$ and a supplied exponent $\ell$ satisfying

$$w^2\equiv25^\ell\pmod{2^{23}}.$$

Lean verifies that the order of 25 modulo $2^{23}$ is $2^{20}$. Thus exponent readings add modulo $2^{20}$ under multiplication. The valuation readings add exactly. The [720 individual readings](Checks12.lean) cover $17\cdot12$ fixed evaluations, $32\cdot12$ corrections and $12\cdot11$ differences divided by 467775. Each individual valuation is at most 393, so 416 known binary digits leave the 23 needed after division. Both 135 and 467775 are odd.

At the eleven retained roots the eighteen elements give a matrix $A$ of 22 rows and 18 columns. Equal products for exponent lists $x,y$ imply $Ax\equiv Ay\pmod{2^{20}}$. For each choice of matching seed, [Tables12](Tables12.lean) checks an $18\times22$ matrix $B$ giving

$$BA\equiv \begin{pmatrix}I_{17}&h\\0&\rho\end{pmatrix}
\pmod{2^{20}},\qquad \rho\not\equiv0\pmod{2^{20}}.$$

The first seventeen columns require $12\cdot18\cdot17=3{,}672$ entries. Each final pivot $\rho$ is a sum of five terms. All 41,580 pass.

In the last equation $\rho$ can contribute at most nineteen of the required twenty factors of two. So the difference of the last exponents is even. Reducing the other seventeen equations modulo two shows that every corresponding pair of exponents has the [same parity](Parity12.lean).

Remove the shared low bits and halve. Exact valuation equality persists. For products of squared units cancellation gives equality of their squares. Each product is 1 modulo four, so the two products cannot be negatives. They remain equal. [Induction](Independent12.lean) recovers every bit, forcing $x=y$.

This contradicts the collision in Section 6 and [rules out all $e\ge425$](Exclusion12.lean). With Section 4 it proves **twelve_iff** for every natural run count.

## 9. The last case visible on the slider

At 16 low bits three cases still have zero residue. The remainder pairs modulo 1,024 and 3,465 are $(7,2175)$, $(12,3002)$ and $(25,25)$. The [slider](index.html#depth) lets you inspect each.

[Depth12](Depth12.lean) proves that exactly the precisions 17, 18 and 19 leave the last case alone. Its seed has index 6. The four small remainders are 7, 0, 4 and 3, equivalent to 25 modulo $9\cdot5\cdot7\cdot11=3465$. At 20 bits its pivot reads $524288=2^{19}$. Twenty is the exact uniform threshold for this particular test.

The pair of remainders describes a class of hypothetical large solutions. Many integers have those remainders. The genuine hit $n=25$ has $e=34$ and was settled in Section 4. The 20 bits used to check a pivot, the 24 bits needed to name a legal subset, and the 25 bits needed to include the warning answer three different questions.
