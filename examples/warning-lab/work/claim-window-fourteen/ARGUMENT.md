# Why 29 is the only hit

[Guide](README.md) · [Experiment](index.html) · [Proof map](MAP.md)

## 1. Counting labels

For $n$ labeled runs and an allowance of $k$ swaps, put

$$S_k(n)=\sum_{j=0}^k\binom nj.$$

A hit means the guarded report needs one more bit than the unguarded report. With fixed-width messages, identifying all legal subsets exactly and giving all violations one common answer, a hit occurs if and only if $n>k$ and $S_k(n)$ is a power of two. A warning consumes no label when a violation cannot occur.

For $n=29$ every subset pairs with its complement. Exactly one member contains at most fourteen runs. Thus $S_{14}(29)=2^{28}=268{,}435{,}456$. The extra label raises the minimum from 28 to 29 bits. [Threshold14](Threshold14.lean) also proves that any fifteen or more changes at this run count send label 268,435,456 and the receiver reads overflow.

There are two questions. Can the odd divisor argument be repaired? And can a second hit be excluded, no matter how large the run count? The repair is general. The exclusion uses more structure particular to fourteen.

## 2. The unpaired term

Ask when $cS_k(n)\equiv r\pmod{n+1}$ for every $n$ from an arbitrary starting point onward. Here $c,r$ are fixed natural numbers. [EvenResidue](EvenResidue.lean) proves the exact answer.

| Allowance | Required constant | Required divisor of $c$ |
| --- | --- | --- |
| Odd | $r=0$ | LCM of the odd indices through $k$ |
| Even | $r=c$ | LCM of the positive even indices through $k$, with empty LCM 1 |

For odd $k$ pair sizes $(0,1),(2,3),\ldots$. For even $k$ pair $(1,2),(3,4),\ldots$. In the second case exactly one term remains outside, $\binom n0=1$. In either pairing,

$$j\left(\binom n{j-1}+\binom nj\right)=(n+1)\binom n{j-1}.$$

Clearing each denominator with the same multiplier proves sufficiency.

To see necessity, a tail guarantee reaches every earlier row. Modulo $q$, a period for column $j$ of Pascal's triangle is $q^j$. Indeed if the preceding column repeats after $s$ rows, the change in the next column across $s$ steps is constant modulo $q$. Taking $q$ blocks cancels that change. Column zero starts the induction. The partial sum through $k$ inherits period $q^k$. To recover any row $n$, set $q=n+1$ and move forward by a sufficiently large multiple of $q^{k+1}$. The new successor is divisible by $q$ and the legal count is unchanged modulo $q$.

For any $q>c+r$, take a row with $n+1=q^{k+1}$. Every partial sum in row $n+1$ through column $k$ is 1 modulo $q$, as in row zero. Looking back one row using Pascal gives alternating residues $1,0,1,0,\ldots$. This forces the stated value of $r$.

For odd $j\le k$ when $k$ is odd, $n=j-1$ gives $j\mid c2^{j-1}$, hence $j\mid c$. For even $k$, proceed by induction through the positive even indices $j$. Suppose all earlier even denominators have been cleared. At $n=j-1$, the partial sum through $j-2$ is one short of saturation. The partial sum through $k$ is saturated. Both give remainder $c$ after multiplication by $c$. Subtracting forces $j\mid c$.

At fourteen, the least positive multiplier is 840. Thus $S_{14}(n)=2^b$ forces

$$n+1\mid840(2^b-1).$$

For a paid warning $b>0$, so $16$ cannot divide $n+1$. Unlike the odd case, the right side still involves $b$. We now give a different route to the unbounded conclusion.

## 3. A polynomial and twelve possible endings

[Reach14](Reach14.lean) derives $14!S_{14}(n)=P(n)$ using the same marked-subset identity, with integer subtraction. The monic polynomial is

$$
\begin{aligned}
P(X)={}&X^{14}-77X^{13}+2821X^{12}-62881X^{11}+947947X^{10}\\
&-10081071X^9+77889383X^8-435638203X^7+1793239448X^6\\
&-5043110072X^5+11111159696X^4-8346754416X^3\\
&+30605906304X^2+57424792320X+87178291200.
\end{aligned}
$$

At a hit we have $P(n)=42567525\cdot2^e$ where $e=b+11$. At 29 this means $e=39$.

Use the integer polynomial $Q$ defined by $P(x)-P(y)=(x-y)Q(x,y)$. In particular $Q(y,y)=P'(y)$. If $x\equiv y\pmod{2^t}$, then $Q(x,y)\equiv P'(y)\pmod{2^t}$. For $2^{25}\mid P(n)$, the following are necessary.

1. For $r=n\bmod256$, $65536\mid P(r)$. Every derivative is zero modulo 256, checked on all 256 residues.
2. For $t=n\bmod8192$ and each $d$ in $256,512,1024,2048,4096$, if $d\mid P'(t)$ then $8192d\mid P(t)$. Both $P(n)$ and $P(n)-P(t)$ have this divisibility.

[Branches14](Branches14.lean) first filters using the low byte and then checks the 32 extensions of each surviving byte. Every survivor is one of the following twelve rows. Here $v_2$ counts factors of two.

| Index | Ending modulo 8192 | Lift modulo 2⁶⁰ | Derivative valuation |
| ---: | ---: | ---: | ---: |
| 0 | 11 | 23,786,418,652,504,075 | 9 |
| 1 | 12 | 196,439,268,941,348,876 | 9 |
| 2 | 14 | 1,082,423,027,137,216,526 | 10 |
| 3 | 29 | 823,417,461,658,353,693 | 12 |
| 4 | 1670 | 1,149,379,189,691,311,750 | 10 |
| 5 | 2056 | 284,862,058,393,217,032 | 8 |
| 6 | 3012 | 844,080,972,688,583,620 | 9 |
| 7 | 4109 | 8,729,482,326,519,821 | 12 |
| 8 | 4707 | 554,848,726,503,731,811 | 9 |
| 9 | 5127 | 504,379,105,685,042,183 | 8 |
| 10 | 6153 | 171,882,745,794,369,545 | 9 |
| 11 | 6949 | 681,134,777,779,968,805 | 11 |

Take $k\ge13$ and a certified representative $s_i$ of each ending with $2^{k+12}\mid P(s_i)$. If $2^{k+12}\mid P(n)$ then $n$ matches one row modulo 8192. The divided difference $Q(n,s_i)$ has the derivative valuation in that row, at most 12. Dividing out those powers of two proves

$$n\equiv s_i\pmod{2^k}.$$

## 4. Small and intermediate exponents

For $n\ge154$ we have $n^{14}\le2P(n)$. In $2P(n)-n^{14}$ the leading pair is $n^{13}(n-154)$. In each subsequent pair the positive even power controls the negative odd power below it. The quadratic, linear and constant terms are positive.

| Exponent | Size consequence | Check |
| --- | --- | --- |
| $e<72$ | $n<154$ | Exact power test on those rows. Above fourteen only 29 works. |
| $72\le e<700$ | $n<2^{52}$ | Every allowed 60-bit ending is at least $2^{52}$. |
| $700\le e<4110$ | $n<2^{680}$ | Every allowed 688-bit ending is at least $2^{680}$. |

For example, the middle line uses $85135050\cdot2^{699}<(2^{52})^{14}$. Lean checks the three size comparisons and the representatives' divisibility directly.

The earlier bounded milestone also checked that $e\ge4110$ forces an ending of at least $2^{4090}$ modulo $2^{4098}$. The full proof now discards that cutoff. From here on assume **$e\ge4109$**. The two arguments overlap by one exponent. We know which of twelve endings applies modulo $2^{4097}$, with no upper bound on $n$ or $e$.

## 5. What is measured at the roots?

We use integer combinations of the fourteen coordinate polynomials in [BasisData14](BasisData14.lean), each divided by 945. The first two give 1 and $X$. [Order14](Order14.lean) proves closure at the roots by checking all 196 products after clearing denominators and reducing by the monic equation $P(X)=0$. [basis.py](basis.py) explains how to regenerate the coordinates.

For any such element $G$ let $M(G)$ be the integer resultant of $P$ with the numerator $945G$. It equals the product of that numerator over the roots, counted with multiplicity. We need the product of $G$ itself. Put $B=945^{14}$. Closure gives $M(G)M(H)=B M(GH)$, hence $B^t\mid M(G)^{t+1}$ for every natural $t$. Writing $|M(G)|=gu$ and $B=gv$ with $g$ their gcd, we obtain $v^t\mid gu^{t+1}$, hence $v^t\mid g$. Taking $t=g$ forces $v=1$. Therefore [the norm](Norm14.lean) $N(G)=M(G)/B$ is an integer. Call $G$ pure if its norm is a nonnegative integer power of two.

Over the complex numbers $P$ has seven conjugate pairs. To check there are no real roots, [Arch14](Arch14.lean) proves positivity on four intervals.

- At negative $x$, complete a square using the quadratic, linear and constant terms. All the higher terms help.
- From 0 to 2, group each negative odd term with the even term immediately below it.
- From 2 to 3 do the same in powers of $x-2$.
- For $y=x-3\ge0$, subtract $(y^7-35y^6/2)^2+(18y^6-5551y^5/36)^2$ from $P(y+3)$. The remaining coefficients are nonnegative with a positive constant.

Consequently the norm is nonnegative and is the square of the product of the seven representative magnitudes.

## 6. How the last two roots participate

In the 2-adic integers every odd denominator is invertible. For each seed used in the large range, put $d_i=2^{v_2(P'(s_i))}$. The polynomial

$$P(s_i+2^{4097}Z)/(2^{4097}d_i)$$

has integral coefficients, even constant term and odd linear coefficient. [Roots14](Roots14.lean) applies Hensel's lemma at zero. This gives twelve distinct roots $r_i$ agreeing with the respective seeds modulo $2^{4097}$.

Dividing by their linear factors leaves a monic quadratic $X^2+aX+b$. Evaluate at 0 and 1. The product of the twelve linear factors at these points is congruent modulo $2^{36}$ to 23,770,847,744 and 18,346,758,144. They contain 9 and 12 factors of two, respectively. The product equations imply

$$b\equiv99899492,\qquad 1+a+b\equiv7978065\pmod{2^{19}}.$$

[Quadratic14](Quadratic14.lean) completes the square exactly, giving $(X-s)^2-128^2w$ with $w\equiv3\pmod4$. Work in the two-coordinate algebra where $j^2=w$. Its two roots are $s+128j$ and $s-128j$. The product of the two evaluations is

$$Q_w(u+vj)=u^2-wv^2,\qquad u+vj=G(s+128j).$$

This quadratic norm is separate from the divided difference of Section 3. [Paired14](Paired14.lean) proves that the product of the twelve ordinary evaluations times this quadratic norm equals $N(G)$.

Here is the essential observation. If $4\mid Q_w(u+vj)$ then both $u$ and $v$ are even. Indeed, modulo 4 we get $u^2+v^2$, and the only possible squares are 0 and 1. Divide both coordinates by two and repeat. If the nonzero quadratic norm has valuation $l$, we can remove $2^{\lfloor l/2\rfloor}$ from both coordinates. [PairTag14](PairTag14.lean) verifies this without assigning either of the two missing roots a separate ordinary reading.

## 7. A record that must collide

Take twenty pure factors, assign each an exponent in $0,\ldots,m-1$, and let $U$ be the resulting product. Suppose $N(U)=2^D$. Write $U(r_i)=2^{v_i}x_i$ with $x_i$ a unit. The quadratic norm has valuation $l=D-\sum v_i$. Record

1. the twelve valuations and $D$,
2. the six integer parts of the base-two logarithms of the magnitudes at six representative complex roots,
3. the twelve units and the two normalized quadratic coordinates modulo $2^{96}$.

Only nineteen entries have ranges growing with $m$. Each of these is a linear function of the exponents before rounding. The last group has a fixed finite range. [Boxes14](Boxes14.lean) supplies a box large enough that the $m^{20}$ lists outnumber the records, which are bounded by a constant times $m^{19}$. Two different lists have products $U,V$ with the same record.

For $q=0,\ldots,14$ form the integer

$$E_q=N(U+qV)-(1+q)^{14}N(V).$$

On the 2-adic side, factor out $2^{\sum v_i+2\lfloor l/2\rfloor}$. This removes at least $D-1$ factors of two. The remaining products agree modulo $2^{96}$ by the matching unit and coordinate records. Thus [the congruence](Congruence14.lean) gives $2^{D+95}\mid E_q$.

The first six complex magnitudes agree within a factor of two. Equality of the norms bounds the seventh ratio by $2^6=64$. From the triangle inequality and $q\le14$ we obtain [the size bound](Size14.lean)

$$|E_q|\le(78^{14}+15^{14})\,2^D<2^{D+95}.$$

Each $E_q$ must be zero. Fifteen evaluations determine a polynomial of degree at most fourteen. Write $V(r_i)=2^{v_i}y_i$. After [interpolation](Force14.lean), substitute $q=-x_i/y_i$ in the polynomial identity. This is allowed because $y_i$ is a 2-adic unit. A factor on the left vanishes. On the right $(1+q)^{14}N(V)$ can vanish only at $q=-1$. Thus $x_i=y_i$ at each ordinary root.

This gives the [collision theorem](Depend14.lean). For **any twenty pure factors**, two distinct exponent lists give identical products at all twelve ordinary roots.

## 8. How a large solution would supply twenty pure factors

The [witness file](witnesses.json) contains nineteen fixed partner pairs and forty-five correction pairs. For a fixed pair, Lean checks $G(z)Y(z)=2^d$ at every root. Taking products gives $N(G)N(Y)=2^{14d}$. Both norms are nonnegative integers, so each is a power of two.

Now suppose the large solution exists. Put $A=42567525=243\cdot25\cdot49\cdot11\cdot13$. We will remove these odd factors from the norm of $n-X$.

| Full modulus $m$ | Select a pair by | Pairs | Adjustments |
| ---: | --- | ---: | ---: |
| 243 | $n\bmod9$ | 9 | 243 |
| 25 | $n\bmod5$ | 5 | 25 |
| 49 | $n\bmod7$ | 7 | 49 |
| 11 | $n\bmod11$ | 11 | 11 |
| 13 | $n\bmod13$ | 13 | 13 |

For each pair $U_m,V_m$ the product at a root is $m2^{d_m}$. For each full remainder $t=n\bmod m$, [Adjust14](Adjust14.lean) verifies the 341 adjustments

$$(t-z)U_m(z)=mA_m(z),\qquad Q(t,z)V_m(z)=mB_m(z).$$

[Patch14](Patch14.lean) transfers these identities to $n$ because $n-t$ and all coefficients of $Q(n,X)-Q(t,X)$ are multiples of $m$.

Multiplying each quotient by the other four factors gives five divisions of a common numerator. For $m$ in the order of the table, the integers $26,1,-12,-4,6$ satisfy $\sum_m c_m A/m=1$. [Combine14](Combine14.lean) uses this identity to obtain two elements with

$$A G(z)=(n-z)\prod_m U_m(z),\qquad A Y(z)=Q(n,z)\prod_m V_m(z).$$

Their product contains $(n-z)Q(n,z)=P(n)=A2^e$. The five partner identities supply the second copy of $A$. After cancellation, $G(z)Y(z)=2^{e+\sum_m d_m}$. This makes $G$ the twentieth pure factor.

The discovery calculation used PARI/GP and numerical approximations. The checked proof uses exact integer vectors. The approximations, a class number and completeness of any computed unit group are absent from its premises.

## 9. Recovering the lists would be possible

Fix the matching ending $i$ from Section 3. Omit $r_i$ from the readings, so no unknown fine-scale value of $n-r_i$ has to be supplied. Keep the other eleven ordinary roots. The final factor uses a difference divided by $A$ and five corrections at each retained root.

For each contribution $2^v u$, with $u$ odd, record its valuation and an exponent $h$ with

$$u^2\equiv25^h\pmod{2^{27}}.$$

The order of 25 modulo $2^{27}$ is $2^{24}$, verified by its powers at $2^{23}$ and $2^{24}$. These readings add under multiplication, the first exactly and the second modulo $2^{24}$. [Read14](Read14.lean) proves the transfer from low digits. [Checks14](Checks14.lean) verifies 900 individual readings. There are $19\cdot12$ fixed, $45\cdot12$ corrections and $12\cdot11$ differences. Each individual valuation is bounded by 4,070, so 4,097 known digits suffice to retain 27.

Stacking the readings for eleven roots gives a $22\times20$ matrix $M$. For exponent lists $x,y$ with the same products we have $Mx\equiv My\pmod{2^{24}}$. The [matrix check](Tables14.lean) gives a $20\times22$ matrix $B$ for each omitted root, with

$$BM\equiv\begin{pmatrix}2I_{19}&h\\0&\rho\end{pmatrix}
  \pmod{2^{24}},\qquad\rho\not\equiv0\pmod{2^{23}}.$$

The first nineteen columns require 4,560 entries. The factor of two clears a denominator in the reconstruction. We have to recover **two** low bits of the last exponent to compensate.

In the last row, the pivot $\rho$ supplies at most 22 factors of two. Therefore the last exponents agree modulo four. Subtract their contributions in the other rows. Reducing modulo four gives $2x_j\equiv2y_j$, so every corresponding pair of exponents has the [same parity](Parity14.lean).

Remove the shared low bits and halve. The valuation equalities persist. For the products of squared units, cancellation gives equality of squares. The products are both 1 modulo four, which rules out opposite signs. The equalities of the unit products also persist. [Induction](Independent14.lean) now forces $x=y$.

This contradicts Section 7. [Exclusion14](Exclusion14.lean) rules out every $e\ge4109$ and [FourteenSwaps](FourteenSwaps.lean) combines the two ranges. The only hit is 29.

## 10. How the pivot check covers 540,540 cases

The matching root has twelve possibilities. The five small remainders supply $9\cdot5\cdot7\cdot11\cdot13=45045$ combinations. The matrix projects the last column to a sum of six integers, one for its base term and one for each correction.

[Pivot14](Pivot14.lean) groups the base, 9 and 5 terms on the left. The negatives of the 7, 11 and 13 terms go on the right. A zero pivot requires equality of the resulting left and right values. A supplied [decision tree](Separator14.lean) colors the left values and right values modulo $2^{22}$. Lean checks the colors on all $12\cdot9\cdot5=540$ left inputs and $12\cdot7\cdot11\cdot13=12012$ right inputs. Matching residues must have the same color. Only the designated pair is allowed a shared color. A direct equality check shows it really does match.

That pair has root index 3 and small remainders $(2,4,1,7,3)$. The root ends with 29 modulo 8,192. The small remainders mean 29 modulo 45,045. Its pivot is zero in the lowest 22 bits and is $2^{22}=4{,}194{,}304$ at 23 bits. This proves 23 necessary and sufficient for distinguishing every pivot in this certificate from zero.

The real integer $n=29$ has $e=39$ and was settled near the beginning. The two remainders identify a class of hypothetical large solutions. They do not identify a unique integer. The [interactive reader](index.html#depth) lets you inspect the distinction.
