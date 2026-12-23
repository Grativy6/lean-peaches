# Why one ending survives

[Overview](README.md) · [Proof sources](MAP.md) · [Reader](index.html)

## 1. Set up a possible later hit

Let $S_k(n)=\sum_{i=0}^k\binom ni$ and $S=S_{16}$. The width test is exactly $n>16$ and $S(n)=2^b$. We study $b=p^a$ with p prime and $a\ge1$.

We use three earlier facts, all included in this replay.

* The first hit is $n=33$, with $S(33)=2^{32}$. For any later hit $b\ge16\,775\,000$. The earlier proof excludes rows below $2^{1048572}$ except 33, then uses $n^{16}\le2^{2152}S(n)$.
* At any later hit, the low four bits $s=n\bmod16$ determine the low 37 bits of n. Indeed $2^{33}\mid S(n)$, and on each branch s the condition specifies exactly one residue $z_s$ modulo $2^{37}$. The prior table supplies all sixteen residues and checks them by the original binomial recurrence.
* Two later hits with the same four low bits coincide. This result applies to the later rows only. The first row can share its ending with a later one.

The first two facts make the arithmetic tests finite. The third turns a forced ending into a bound on the number of rows.

## 2. A shift shared by all rows

Let $L_k$ be the LCM of the positive indices through k, with $L_0=1$. For all nonnegative integers $j,t$,

$$ L_k S_k(j+t)\equiv L_k S_k(j)\pmod t. $$

At $j=0$, multiply each positive-index term by $L_k$ and use $i\binom ti=t\binom{t-1}{i-1}$ for positive t. The zero shift is immediate. Then induct on j using $S_k(m+1)=S_k(m)+S_{k-1}(m)$ for positive k and $L_{k-1}\mid L_k$. Thus at a hit, for $0\le j\le16$,

$$ n-j\mid 720720\cdot2^j(2^{b-j}-1). $$

The multiplier is $L_{16}$. The upper neighbor also satisfies $n+1\mid1680(2^b-1)$, by pairing adjacent terms and using the LCM of 2, 4, …, 16. The two constants came from the preceding study. [ShiftLaw](ShiftLaw.lean).

## 3. Reading the same sign in two places

Suppose b is odd. Select the ten positive numbers

$$ n+1,\quad n,\quad n-2,\quad n-4,\quad\ldots,\quad n-16. $$

For each selected number m the divisibility just proved gives

$$ m\mid6435\cdot7\cdot 2^t(2^w-1) $$

for some t and odd w. We used $720720=6435\cdot7\cdot16$ and $1680\mid720720$.

Every prime r dividing $2^w-1$ is odd and 2 is a square modulo r, since $(2^{(w+1)/2})^2\equiv2$. The criterion for 2 to be a quadratic residue gives $r\equiv1$ or $7\bmod8$. All divisors of $7(2^w-1)$ therefore have one of these same two remainders.

Remove all factors of 2 from m to obtain u and let $g=\gcd(m,6435)=\gcd(u,6435)$. Cancellation gives $u/g\mid 7(2^w-1)$. In particular **u and g agree up to sign modulo 8**. Light a lamp if the odd argument is 3 or 5 modulo 8. The lamp gives the same answer on u and g.

* From the four-bit ending s, use $z_s$ and apply the shift. Each of the 160 resulting values retains at least three bits after removing its factors of two. [TenReadings](TenReadings.lean) checks this explicitly. The corresponding real row gives the same odd remainder by [LocalSign](LocalSign.lean).
* From $r_0=n\bmod6435$, apply the shifts to $r_0+6435$ and take the gcd with 6,435. Adding the modulus keeps all arguments positive.

There are 15 ten-bit words in the 16-row table. The sole tie is 0111 with 1111. Both give **0011001100**, as does the second reader at remainder 7. Thus a fixed-width extra record disambiguating the table needs two possible states. The first of the four bits suffices. The table alone proves no existence of hits in the tied classes.

The columns at $n+1,n,n-2,n-4,n-12$ already preserve all 15 words. Their mask with the first column most significant is 964. Over all 1,024 masks, [FiveLamps](FiveLamps.lean) rules out every fixed selection costing less than five. The separate survey counts 14 optimal masks, 206 compatible pairs out of $16\cdot6435$, and 186 distinct compatible remainders. Those counts describe a screen for odd b. Further tests can only remove candidates.

## 4. Two adjacent factors

For the moment take $p>16$, so b is odd. Set $M=2^b-1$. The lower and upper neighbors split as

$$ n=cx,\qquad n+1=dy,\qquad c\mid720720,\quad d\mid1680,\qquad x,y\mid M. $$

For any prime divisor of M, the order of 2 divides $p^a$ and is greater than one. Consequently every divisor of M is 1 modulo p. Also $2^b\equiv2\bmod p$ by repeated application of Fermat. Because $p>16$, $S(n)\bmod p$ depends only on n modulo p. Therefore

$$ p\mid(c+1-d),\qquad p\mid(S(d-1)-2). $$

In particular it is unnecessary to assume c and d are smaller than p.

Every divisor of x and y is 1 or 7 modulo 8. None can have a factor 2, 3, 5, 11 or 13. Put $B=16\cdot6435$. Since $c\mid 7B$ and x is coprime to B, the only possibilities for c are $g$ and $7g$, where

$$ g=\gcd(n,B)=\gcd(s,16)\gcd(r_0,6435). $$

Use the analogous choices at $n+1$ for d and require c and d coprime. [TwoChoices](TwoChoices.lean).

For each of the 6,435 remainders the proof lists **every** matching ending, then checks both choices for each factor. Let G be the gcd of the absolute differences in the two divisibilities above. The quotient $G/\gcd(G,720720^{64})$ must still be divisible by p. For $G=0$ the quotient is zero. The power 64 is a convenience. We only need p to be coprime to the divisor removed. The [finite check](AllSigns.lean) covers nine consecutive blocks of 715 inputs. [SevenCases](SevenCases.lean) turns it into the following implications.

| c | d | Ending as an integer | Possible base p after this step |
| ---: | ---: | ---: | --- |
| 1 | 2 | 1 | Any remaining base, with **n ≡ 1 modulo 6,435** |
| 6 | 7 | 6 | 31 |
| 9 | 10 | 9 | 17 |
| 11 | 12 | 11 | 31 |
| 14 | 15 | 14 | 8,191 |
| 15 | 16 | 15 | 43 or 127 |
| 77 | 2 | 13 | 19 |

The earlier pilot found 50 candidates using only two neighbors. The proof goes straight to these seven implications. In particular it does not depend on the pilot’s table being complete.

## 5. A second digit rules out five prime bases

Factor $M=(2^p-1)H$ where H is the sum of the first $p^{a-1}$ powers of $2^p$, starting at power zero. A prime q dividing H cannot divide $2^p-1$. Otherwise the geometric sum is $p^{a-1}$ modulo q and q must equal p. But $2^p\equiv2\bmod p$.

Thus for every prime q dividing H, the order of 2 divides $p^a$ but does not divide p. It must be divisible by $p^2$. Every divisor of H is consequently **1 modulo p²**. This includes $H=1$ when $a=1$.

For some divisor u of $2^p-1$ this gives

$$ n\equiv cu\bmod p^2,\qquad 2^b\equiv 2^p\bmod p^2. $$

The shift law lets us reduce the argument of S modulo $p^2$ too, because $p>16$ is coprime to $L_{16}$. So one of the few residues $S(cu\bmod p^2)$ must agree with $2^p$ modulo $p^2$. [SecondDigit](SecondDigit.lean) · [ShortTable](ShortTable.lean).

| p | c tested | Required remainder | Number of divisors u tested per c |
| ---: | --- | ---: | ---: |
| 17 | 1, 9 | 155 | 2 |
| 19 | 1, 77 | 116 | 2 |
| 31 | 1, 6, 11 | 374 | 2 |
| 43 | 1, 15 | 303 | 8 |
| 127 | 1, 15 | 4,574 | 2 |

None matches. The tests include the ordinary shape c = 1. [FiveBases](FiveBases.lean) uses the Lucas–Lehmer sufficiency theorem for the four prime numbers $2^p-1$ in the table. At 43, Lean checks the product of the distinct primes 431, 9,719 and 2,099,863 and covers the eight divisors by splitting the product.

## 6. An absent remainder rules out a whole class

For $p=8191$, take $q=573371=70p+1$. Here $70\mid p-1$, so $p^a\equiv p\bmod(q-1)$ for every $a\ge1$. It follows that $2^{p^a}\equiv563303\bmod q$. That remainder never occurs in S.

A direct count would require a full period of 573,371 rows. The proof uses a shorter certificate. For a required remainder z, let $F(X)$ be the integer polynomial for $16!(S(X)-z)$ reduced modulo q. This polynomial can be built by taking $A_0=1$ and

$$ A_{k+1}=(k+1)A_k+X(X-1)\cdots(X-k). $$

The identity $A_k(n)=k!S_k(n)$ comes from the prior cleared-count result. [ListEquation](ListEquation.lean) checks the coefficient lists against it.

Start with $R=X$. Process the remaining binary digits of q from high to low. For each digit e the certificate gives T and a new remainder $R'$ satisfying the coefficient identity

$$ X^e R^2=F T+R'. $$

If $F(x)=0$, the last R must therefore take the value $x^q=x$ at x in the field modulo q. But the final two supplied polynomials V, W satisfy

$$ R V=F W+1+X V. $$

At the same x this would force $0=1$. Thus no row can give z. [NoRoot](NoRoot.lean) proves this implication for arbitrary supplied lists. The constructor only proposes identities. Lean checks every coefficient. The Python and browser calculations use Pascal’s rule instead.

### Reach the smaller bases

The same argument works whenever the powers can be grouped by their residues. For a given base p, choose A and T. For each $0\le i<T$ use a suitable prime q, a period d with $2^d\equiv1\bmod q$, and check

$$ p^{A+i+T}\equiv p^{A+i}\pmod d. $$

Then $a=A+i+Tm$ has the same required remainder for every nonnegative m. [Repeated](Repeated.lean) proves the reduction. The [panel data](panels.json) gives every modulus, period and target.

| Base p | Start A | T | Prime moduli used |
| ---: | ---: | ---: | --- |
| 2 | 8 | 10 | 7,937, 353, 1,409, 2,729 |
| 3 | 5 | 4 | 541, 331 |
| 5 | 4 | 1 | 101 |
| 7 | 4 | 2 | 197, 3,137 |
| 11 | 3 | 1 | 3,631 |
| 13 | 3 | 1 | 35,153 |
| 8,191 | 1 | 1 | 573,371 |

For each of the first six bases, $p^A<16\,775\,000$, so every possible later hit has $a\ge A$. This is where the earlier size theorem is used. Row 33 itself uses p = 2 and a = 5, outside the exclusion. Twenty exponent classes require seventeen distinct pairs $(q,z)$ because three checks repeat at base 2. These are sufficient choices. The proof makes no minimality claim for the certificate count.

## 7. Return to the original question

The cases above leave only c = 1, d = 2, ending 0001 and $n\equiv1\bmod6435$. The base must be at least 23 and cannot be 31, 43, 127 or 8,191. The two factors n and $(n+1)/2$ are coprime divisors of $2^b-1$, so their product divides it. We also have $n\equiv1\bmod p$.

The inherited separation theorem on the same ending as 33 gives exactly 36 factors of two in $n-33$, hence $n\equiv1\bmod32$. Combining the three coprime moduli gives

$$ n\equiv1\pmod{205920p}. $$

No two later hits share an ending. Therefore **at most one later row across all prime-power exponents** is possible. Across the entire family, the answer to “Does 3 divide n?” is yes exactly at row 33. The [final Lean statements](OneEnding.lean) return to ordinary binomial coefficients and to the original fixed-width predicate.

## Unresolved

The surviving necessary conditions do not decide existence. In particular the imitations in the reader match several numerical conditions but fail the integer equality. Exponents divisible by two or more distinct primes remain outside the prime-power theorem. The ten-reading identity still applies to every odd exponent, including mixed ones.
