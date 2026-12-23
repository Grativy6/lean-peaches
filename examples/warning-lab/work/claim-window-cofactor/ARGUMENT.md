# Why the multiplier returns

[Study](README.md) · [Interactive reader](index.html) · [Proof map](MAP.md)

## 1. The exact question

Write $S_k(n)=\sum_{j=0}^k\binom nj$. A later hit means $n>2k+1$ and $S_k(n)=2^b$. The earlier width proof makes this an exact test on labeled subsets with a single shared overflow warning. The first hit is always $2k+1$ for $k>0$, with exponent $2k$.

Fix $a\ge1$, a prime p and $e\ge1$, and suppose $b=ap^e$. Put

$$ R=2^a-1,\qquad H=\sum_{i=0}^{p^e-1}(2^a)^i,\qquad 2^b-1=RH. $$

When $p\nmid R$, every divisor of H is 1 modulo p. Indeed, if a prime q divides H, the multiplicative order of 2 modulo q divides $ap^e$. If that order divided a, every term in the sum would be 1 modulo q. This forces $q\mid p^e$, so $q=p$ and $p\mid R$, impossible. Thus p divides the order and hence $q-1$. Products preserve the congruence. We also have $2^b\equiv2^a\bmod p$ by repeated application of Fermat’s little theorem. [PrimePart](PrimePart.lean).

## 2. From one row to a finite set of smaller questions

Let $L_k$ be the LCM of 1 through k and $C=L_kR$. The identity $j\binom nj=n\binom{n-1}{j-1}$ gives $n\mid L_k(S_k(n)-1)$. Thus

$$ n=cx,\qquad c\mid C,\qquad x\mid H $$

for some c and x. If $p>k$ and $p\nmid R$, then $n\equiv c\bmod p$. By the digit theorem for the first k binomial terms,

$$ S_k(c)\equiv S_k(n)\equiv 2^a\pmod p. $$

This motivates a test independent of n and e. Does any positive divisor c of C have the required remainder? When $p>k$ divides R the test still passes, by taking $c=p$ and using $S_k(p)\equiv S_k(0)=1\bmod p$. This case alone does not give the factorization with $x\equiv1\bmod p$. [Anchor](Anchor.lean).

Define the finite set

$$ E(k,a)=\bigcup_{\substack{c\mid C\\ S_k(c)\ne2^a}} \{q\text{ prime}:q\mid |S_k(c)-2^a|\}. $$

For a prime p the test passes **if and only if** there is a row of exact count $2^a$ or $p\in E(k,a)$. Any exact smaller count occurs at a divisor of C by the same raw identity. In particular there is an exact row if and only if arbitrarily large primes pass the test.

Now suppose $p>k$ and $p\notin E(k,a)$. A true count of $2^{ap^e}$ forces a true count of $2^a$. Since $ap^e>a$, monotonicity gives a strictly smaller row c. It is unique for positive k. If $c\le k$, every subset is legal and $c=a$. Otherwise c is another hit. This last distinction is why descent need not contradict the first hit theorem.

For the first hit beyond halfway, a multiplier $a>k$ outside the exceptions would have to be $2k$. For $k<a<2k$ an exact row is impossible for any hit sequence. [Descent](Descent.lean) gives the precise hypotheses.

### A small false lead

At $k=2,a=3$ the candidate divisors of $C=14$ are 1, 2, 7 and 14. Their counts are 2, 4, 29 and 106. The absolute differences from 8 are 6, 4, 21 and 98. The exceptional primes are 2, 3 and 7. Modulo 3, the count 29 agrees with 8. Modulo 11, no count in the list agrees. The actual sequence jumps over 8 between rows 3 and 4.

## 3. Why the square root suffices for even k

For even $k=2m>0$, pair terms in the partial sum. The upper neighbor obeys $n+1\mid D_k(S_k(n)-1)$ where $D_k=2L_m$ divides $L_k$. So in addition to $n=cx$ we have

$$ n+1=dy,\qquad d\mid D_k R,\qquad y\mid H. $$

As consecutive numbers are coprime, c and d are coprime too. Both divide C, hence **$cd\mid C$**. If $p>C+1$, then p exceeds R and $c+1\equiv d\bmod p$ forces $c+1=d$. This gives $c(c+1)\le C$ and $c\le\lfloor\sqrt C\rfloor$.

A convenient sufficient condition for this specific c to be exact is

$$ p>\max\{k,\ C+1,\ S_k(\lfloor\sqrt C\rfloor)\}. $$

Both sides of the count congruence are then strictly below p. This is the predicate called Far in the proof. At k = 16, the simpler bound $p\ge 2^{8(a+20)}$ suffices. Indeed $C=720720(2^a-1)<2^{a+20}$. For $n,k\ge2$ one has $S_k(n)\le n^k$, by the elementary quadratic case and the ratio of successive binomial coefficients. The count at the square root is thus bounded by $C^8$. [Adjacent](Adjacent.lean) · [WindowBound](WindowBound.lean).

## 4. What can the smaller row be at sixteen swaps?

For $1\le a\le16$ it is a. The next 15 powers are skipped, beginning one message short at $S_{16}(17)=131071$. Exponent 32 occurs at 33 runs. A prior result gives $b\ge16\,775\,000$ for any hit beyond row 33. Thus at $16<a<16\,775\,000$ with $a\ne32$ the finite exception list is compulsory whenever $p>16$. In particular no prime satisfying the sufficient bound in Section 3 can work. The size condition on p depends on a.

For the remaining comparisons put $s=n\bmod16$, $r=n\bmod6435$. When $p>16$ and $p\nmid R$, no prime $\le16$ divides either x or y. The known factors of n and its neighbor therefore supply

$$
\begin{aligned}
\gcd(c,16\cdot6435)&=\gcd(s,16)\gcd(r,6435),\\
\gcd(d,16\cdot6435)&=\gcd(s+1,16)\gcd(r+1,6435).
\end{aligned}
$$

[Stamp](Stamp.lean) proves this directly. It does not require p to exceed 6,435.

### Comparing signs on the two parities

At a sixteen-swap hit, every shift $0\le j\le16$ satisfies

$$ n-j\mid720720\,2^j(2^{b-j}-1). $$

For $b-j$ odd, every divisor of $2^{b-j}-1$ is 1 or 7 modulo 8. The reason is that 2 is a square modulo each of its prime factors. Since $720720=16\cdot7\cdot6435$, the odd part of $n-j$ therefore agrees up to sign modulo 8 with $\gcd(n-j,6435)$. The same test works for $n+1$ when b is odd. Light one lamp for remainder 3 or 5 and leave it dark for 1 or 7.

An earlier lifting theorem gives the low 37 bits of any later row from s. All shifts in use retain enough low bits to read their odd parts modulo 8. The second calculation uses only r. For odd b we reuse the ten comparisons at $n+1,n,n-2,\ldots,n-16$. For even b the new eight comparisons use $n-1,n-3,\ldots,n-15$. Two endings give the same eight comparisons exactly when they agree, or both are even and agree modulo 8. [OtherEight](OtherEight.lean).

For the large-prime case, substitute $c=a,d=a+1$ for $1\le a\le16$. Filtering the 6,435 possible remainders against both gcds and the matching set of lamps gives

* $n\equiv a\bmod120$ in all sixteen cases. In fact $n\equiv a\bmod120p$.
* $n\equiv a\bmod16$ if a is odd or a multiple of 8. Otherwise at most two endings occur.
* Modulo 6,435 the remainder must equal a for a = 1, 2, 12, 13. The modulus 495 suffices as a necessary congruence for a = 10, 11. The remaining guaranteed moduli are 15 for a = 6, 7 and 45 for the other cases.

For $a=32$ repeat with $c=33,d=34$. The only ending is 0001 and r must be 33. An earlier theorem gives exactly 36 factors of two in $n-33$ on that ending. [HalfwayAgain](HalfwayAgain.lean) · [WholeRange](WholeRange.lean).

## 5. Removing the cutoff for doubles and triples

At $a=2,3$ and $p>16$ we can use the same two gcds with unknown c and d because R is only 3 or 7. Each factor is its stated gcd times a divisor of $7R$. If the two chosen factors are not a and $a+1$, p must still divide both differences

$$ c+1-d,\qquad S_{16}(d-1)-2^a. $$

This follows by reducing $n+1$ and n modulo p. The proof checks all possible factor choices attached to the surviving endings and remainders, including cases where a difference is zero. It checks divisibility of the gcd of the absolute differences into $720720^{64}$ times a listed product of primes. A prime above 16 cannot come from the first factor. The only candidates for nonstandard pairs are

| a | Prime bases left by this bound |
| --- | --- |
| 2 | 17, 23, 29, 31, 41, 43, 73, 89, 127, 307, 5693, 8191 |
| 3 | 17, 23, 31, 89 |

The direct survey starts from all divisors, giving 17 combinations for doubles and four for triples. The Lean proof uses the shorter lists forced by the gcds. [SmallScreen](SmallScreen.lean) · [CheckBoth](CheckBoth.lean) · [Exceptions](Exceptions.lean).

### Missing remainders

For each prime base on the list and the smaller primes, compare the required power against complete residue classes of S. The [table](classes.json) gives the modulus q and a cycle of exponents $e=A+i+Tm$ with $0\le i<T$ and $m\ge0$. Each test checks

$$ 2^d\equiv1\bmod q,\qquad a p^{A+i+T}\equiv a p^{A+i}\bmod d. $$

Therefore $2^{a p^e}$ has a fixed remainder z throughout the class. Lean checks a certificate that z never occurs as $S_{16}(n)\bmod q$. The older size theorem excludes $e<A$ for later hits, because $a p^{A-1}<16\,775\,000$. At p = a the exponent is itself a prime power, so the earlier powers-of-2 or powers-of-3 exclusion applies directly.

For example, at a = 2 and p = 5693, every positive e requires remainder 2,263,410 modulo 6,467,249. It is absent. The supplied polynomial identities avoid having to check six million rows in the kernel. For each test, the cleared polynomial F is 16! times the difference of the count and z. A sequence of polynomial identities computes a representative U of $X^q$ modulo F. The final identity $UV=FW+1+XV$ contradicts $X^q=X$ at any potential root in the field. The earlier checker proves this implication for arbitrary supplied coefficient lists. [MixedCycle](MixedCycle.lean) · [Ordinary](Ordinary.lean).

The finite survey separately checks 7,261,897 rows across 25 distinct prime moduli. Those are direct Pascal calculations. The Lean statements cover all n in all 28 exponent classes.

## 6. Read the records

After the exclusions, c = a and d = a + 1 in both mixed families. This gives the following table for **later** hits, now for every prime base, together with the preceding prime-power theorem.

| a | n mod 16 | n mod 6,435 | Additional necessary congruence |
| ---: | --- | --- | --- |
| 1 | 1 | 1 | $n\equiv1\bmod205920p$ |
| 2 | 2 or 10 | 2 | $n\equiv2\bmod51480p$ |
| 3 | 3 | 3 or 6033 | $n\equiv3\bmod720p$ |

There is at most one later hit per four-bit ending, by the earlier uniqueness theorem in the replay. Hence there are at most four later hits across the three families and at most five hits including row 33. The large-prime case at a = 32 uses the same ending as a = 1 and cannot increase that bound.

The records below are residues modulo $2^{37}$, not claimed hits.

| Ending | Residue | Adaptive positions | Fixed positions |
| --- | ---: | --- | --- |
| 0001 | 68,719,476,769 | 1 then 2 | 1 then 11 |
| 0010 | 34,993,570,882 | 1 then 4 | 1 then 11 |
| 0011 | 32,599,907,459 | 1 then 2 | 1 then 11 |
| 1010 | 101,161,025,546 | 1 then 4 | 1 then 11 |

Number bits from the right starting at one. Lean uses zero-based indices. Bit 1 tells the reader whether n is odd. Among the two odd endings bit 2 distinguishes the records. Among the two even ones bit 4 does it. The even pair agrees through bit 3, so this reach is necessary. Four distinct states require at least two binary answers.

Of the 66 unordered position pairs allowing repetition through bit 11, only positions 1 and 11 separate all four records. Row 33 shares 36 low bits with the first candidate. For all five records positions 1, 11 and 37 suffice. On actual hits in the three small families the two adaptive answers plus divisibility by 3 also suffice. Only the possible prime-power rival needs to be distinguished from 33 after the adaptive pair. [Landings](Landings.lean) · [FourDoors](FourDoors.lean) · [QuestionOrder](QuestionOrder.lean).

## 7. A different exclusion at 17

Here b is unrestricted. Suppose $A\mid b$ and write $b=Au$. If $2^{At}\equiv1\bmod q$ and none of $2^{Ai}$ for $1\le i<t$ matches any legal count modulo q, then $t\mid u$. This proves $At\mid b$. [DivisorRule](DivisorRule.lean) applies this argument for any allowance once the missing remainders are supplied.

| A | t | Prime q | Absent remainders | Forced divisor |
| ---: | ---: | ---: | --- | ---: |
| 17 | 4 | 953 | 511, 952, 442 | 68 |
| 68 | 3 | 103 | 56, 46 | 204 |
| 204 | 3 | 613 | 65, 547 | 612 |
| 612 | 3 | 3,673 | 1,151, 2,521 | 1,836 |
| 1,836 | 2 | 38,737 | 38,736 | 3,672 |
| 3,672 | 4 | 5,441 | 2,989, 5,440, 2,452 | 14,688 |

The missing remainders are proved by the same polynomial method. One certificate, for 952 modulo 953, is shared with the double family. The separate [direct check](direct_links.py) sums ordinary binomial coefficients for all 49,520 rows in these periods.

Consequently for any integer equality $S_{16}(n)=2^b$ we have

$$ 17\mid b\quad\Longleftrightarrow\quad14688\mid b. $$

The reverse implication is ordinary divisibility. Since $14688=17\cdot32\cdot27$, if $b=ap^e$ with $17\mid a$, then either $32\mid a$ or $27\mid a$. Otherwise p would have to equal both 2 and 3. Taking $a=17$ excludes **every** such exponent. [Steps](Steps.lean) · [SeventeenLinks](SeventeenLinks.lean).

## Unresolved

The six tests by themselves allow every multiple of 14,688. At that exact exponent, all six demand remainder 1, supplied by row zero. The independent lower bound on later hits rules this exponent out. At any exponent that clears both tests, the original integer equality remains necessary. The unrestricted sixteen-swap problem and the classification across all allowances remain open.
