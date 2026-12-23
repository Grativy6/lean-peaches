# Why eighteen remain

[Overview](README.md) · [Proof map](MAP.md) · [Inspect the lifts](index.html#lifts)

## 1. Separate the integer question from the readings

Let $S(n)=\sum_{i=0}^{16}\binom ni$. A row is a hit when $n>16$ and $S(n)=2^b$ for a natural exponent b. This is equivalent to adding a single overflow answer increasing the fixed width for all labeled subsets of size at most sixteen.

Write $A=\{0,1,\ldots,16,32\}$. Each label r in A has a source. For $r\le16$ take row r, where $S(r)=2^r$. For $r=32$ take row 33. Each subset of a 33-element set pairs with its complement, with exactly one member of each pair of size at most 16. Thus $S(33)=2^{32}$. Only this last example earns the warning bit.

For a proposed period m, a record $(n,b)$ passes if

$$ S(n)\equiv 2^b\pmod q $$

for every prime $q>16$ with $2^m\equiv1\bmod q$. All such tests use one shared n. Call m **tight** if every passing record has $b\bmod m\in A$. Every true equality passes. Conversely, if $b\bmod m\in A$, its source row passes all of these tests, since powers of two repeat after m. Thus at a tight period above 32 the complete set of possible remainders is A, both for passing records and for exact integer powers considered across all rows. For actual warning-bit hits this proves a necessary condition. The saturated source rows have no overflow.

## 2. A table that must preserve every hit

For a chosen prime $q>16$ use a positive d with $2^d\equiv1\bmod q$. A table has two rows of bits.

* The first has a position for every possible count remainder modulo q. Mark it if some input $0\le n<q$ has that count remainder.
* The second has d positions. Mark j if $2^j\bmod q$ is marked in the first table.

The count has period q modulo q because Lucas’s theorem reduces each coefficient with index below q to the one at $n\bmod q$. The power has period d by construction. Thus every genuine match at q leaves a mark at $b\bmod d$.

[RowMask](RowMask.lean) requires the first table to include every count and the second to preserve every possible match. Extra marks could weaken an exclusion. They cannot manufacture one. Lean checks the conditions in chunks of at most 1,024 entries using the original binomial recurrence. The proof includes the primality and cycle checks. The independent [survey](survey.py) advances all 17 count columns by Pascal’s rule, verifying the exact sets of marks. The [constructor](build.py) instead uses ordinary binomial coefficients.

### The first period

Take $m=720720=\operatorname{lcm}(1,\ldots,16)$. For each of 33 prime tables with $d\mid m$, repeat its d-position pattern to cover the first m positions. [Repeats](Repeats.lean) doubles a pattern by shifting a copy of it alongside the old one. The proof shows that a marked index modulo d stays marked in the repeated pattern. Intersecting those patterns with the first m bits set gives exactly

$$ (2^{17}-1)\mathbin{\mathrm{OR}}2^{32}. $$

The first 17 low bits are set, and there is one more at index 32. [Anchor16](Anchor16.lean) checks the intersection. This proves tightness. It also settles the initial experiment at period 27,720 for exact equalities by reduction, since that smaller period divides 720,720 and exceeds 32. The claim about every record passing only the smaller collection of tests would need a separate argument.

## 3. How a period grows

Suppose m is tight. A record that passes at $mf$ also passes at m. Each prime test returning at m still returns at $mf$. Reduce the exponent modulo $mf$. Its only possible form is

$$ r+m j,\qquad r\in A,\quad 0\le j<f. $$

The old answers at $j=0$ have genuine sources. For each other position it suffices to find one returning prime whose table rules it out. The [lift lemma](Lifting.lean) proves this implication using quotient and remainder. [OldEighteen](OldEighteen.lean) checks the complete sequence.

| Factor f | Resulting period | New positions checked | Additional primes |
| ---: | ---: | ---: | ---: |
| 2 | 1,441,440 | 18 | 3 |
| 3 | 4,324,320 | 36 | 5 |
| 5 | 21,621,600 | 72 | 7 |
| 17 | 367,567,200 | 288 | 11 |
| 19 | 6,983,776,800 | 324 | 9 |
| 23 | 160,626,866,400 | 396 | 11 |
| 29 | 4,658,179,125,600 | 504 | 11 |
| 31 | 144,403,552,893,600 | 540 | 10 |

The eight steps checked 2,178 new positions. With the anchor, the proof uses 100 primes and tables covering 125,804 input rows and 63,305 exponent positions. The final period is

$$ M=\operatorname{lcm}(1,\ldots,32)=144403552893600. $$

[OnlyEighteen](OnlyEighteen.lean) states the result in ordinary binomial notation and in the original width predicate. The proof does not assume that b is prime, a prime power or a product of any particular form.

## 4. The size of any later hit

Let $n>33$ and $S(n)=2^b$. The count is strictly increasing, so $b>32$. Since $b\bmod M\in A$, we have $b\ge M$.

For $n\ge32$ the coefficients up to index 16 are nondecreasing. There are seventeen of them, so

$$ 16!\,S(n)\le17\cdot16!\binom n{16}\le17 n^{16}. $$

Set $T=M/16=9025222055850$. Because $17\cdot5^{16}<16!$,

$$ 17(5\cdot2^T)^{16}<16!\,2^M\le16!\,S(n)\le17n^{16}. $$

Thus $n>5\cdot2^T$. The run number needs at least $T+3$ bits. [LargeAddress](LargeAddress.lean) gives both the direct bit-length rule and the corresponding minimum byte count in unsigned binary. In particular, among all run counts with at most **9,025,222,055,852 bits**, the warning costs a bit exactly at 33. Proof and reader keep the huge exponent symbolic.

## 5. The first gap

Suppose a divides M and b, with $a>16$ and $a\nmid32$. Then a divides $b\bmod M$. The only member of A it divides is 0. Consequently $M\mid b$. Equivalently, for every true power either $M\mid b$, or $\gcd(b,M)\le16$, or the gcd divides 32.

Every a from 17 through 31 qualifies. If $b=at$ and t is positive, then $M/a\mid t$. The factorization

$$ M=2^5\,3^3\,5^2\,7\,11\,13\,17\,19\,23\,29\,31 $$

shows the force of this condition. Dividing by such an a removes at most one distinct prime. For a = 18, 20, 24 or 30 all eleven remain. Ten is sharp for this screen since b = M passes and $M/17$ has ten distinct prime divisors. [TenFactors](TenFactors.lean) verifies the minimum and its scope.

There is a further exclusion for a qualifying divisor a. If $b=ap^e$ for prime p, then $M\mid a\gcd(M,p^e)$. By the factorization of the LCM, every prime power dividing M is at most 32. Hence $a\ge M/32=4512611027925$. [ForcedDivisors](ForcedDivisors.lean) verifies this for every qualifying a and every e, including zero.

## 6. What all the prime readings can miss

For a tight period $m>32$, take any exponent b whose remainder belongs to A. Let s be the old source row for that remainder. Choose any lower bound L and set

$$ n=s+(2^m-1)\big(s+32(L+2^b+35)\big). $$

Every returning prime divides $2^m-1$, so n gives the same readings as s. But n is a multiple of 32. The count is odd by the earlier parity theorem. It exceeds $2^b$ since it is at least $1+n$. This is a genuine false positive at an arbitrarily late row. [Inherit](Inherit.lean) proves both directions of the resulting test. This formula describes a witness without writing all its digits. The [survey](survey.py) checks small explicit examples.

## 7. The price of reading the class

The reader receives a **passing** pair $(n,b)$ as defined in Section 1. Equality is still open. Its task is to recover $b\bmod M$. A remainder is taken modulo a positive integer d.

### Reading the exponent directly

Since $33\mid M$, $b\bmod33$ already equals $b\bmod M$. All eighteen labels lie between 0 and 32. For d from 1 through 16 use labels 0 and d to see a collision. For d from 17 through 32 use labels $32-d$ and 32. Thus 33 is least.

### Reading the count or the row

The prime 37 is above 16 and $2^{36}\equiv1\bmod37$ with $36\mid M$. The eighteen powers at the old labels have distinct remainders modulo 37. Thus either $S(n)\bmod37$ or $n\bmod37$ suffices. The latter recovers the former by reducing n before taking the count. [Smallest](Smallest.lean) includes a decoder, and [ReaderResult](ReaderResult.lean) connects it to the legal width at a real hit.

For example, n equal to 7, 17 or 18 modulo 37 gives count remainder 17 and forces exponent class 7 under the promise. A row number equal to 19 modulo 37 cannot pass. This is a different question from whether $S(17)$ itself is a power.

### Why a smaller modulus can fail even with both readings

For each $1\le d<37$, two distinct labels r and t in A have $2^r\equiv2^t\bmod d$. This is a small finite check. That alone would prove ambiguity for the count, but we want the **row** remainder to agree too.

Let x be the source for r. For a desired label t take its source y. Prescribe a new row n congruent to x modulo $2^{37}d^{16}$. For all returning primes q above 16 that do not divide d, prescribe $n\equiv y\bmod q$. There are finitely many such primes since they divide $2^M-1$. Their product is coprime to $2^{37}d^{16}$. The Chinese remainder theorem supplies n as large as desired. Every returning prime that divides d sees the reading at x, which agrees with t by hypothesis.

The earlier integer shift theorem ensures $S(n)\equiv S(x)\bmod d$ because $d^{16}$ divides the row shift. The binary condition also preserves the count modulo $2^{33}$. It has residue $2^r$ there, with $r\le32$, whereas every hit later than 33 has count divisible by $2^{33}$. So the new row is definitely a nonhit.

Perform the construction once for r and once for t, using the same x on the shared side. Adding multiples of M to the proposed exponents preserves the prime readings. We now have two arbitrarily late nonhits passing the tests with different labels and the **same** pair of row and count remainders modulo d. [Copies](Copies.lean) · [JointReader](JointReader.lean).

### The exact criterion for any d

Look only at primes q above 16 that divide d and for which $2^M\equiv1\bmod q$. A reader succeeds exactly when these primes together separate the eighteen powers. Equivalently, for each j from 1 to 32, at least one such q must have $2^j\not\equiv1\bmod q$. This uses the fact that every difference from 1 to 32 occurs between two labels in A.

If those primes fail to separate a pair, the same construction works. Only congruence at the shared primes was needed. If they separate every pair, the row or the count gives all the needed readings. A power of two has no shared prime at all. **No fixed binary suffix of both n and S(n) can identify the class on every passing record.** [WhatCounts](WhatCounts.lean) · [ReaderResult](ReaderResult.lean).

## Unresolved

These minima belong to the stated observation model. They do not give a lower bound on how much a reader would need if given an actual hit. No later hit has been established. The full-period rule allows the old labels to recur at any multiple of M. A final exclusion needs a further constraint.
