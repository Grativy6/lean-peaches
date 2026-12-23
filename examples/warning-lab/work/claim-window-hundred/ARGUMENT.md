# The cost of recognizing one

[Summary](README.md) · [Interactive reader](index.html) · [Source map](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. All results here concern labeled subsets and fixed-width names. Every warning uses the same one additional codeword.

## 1. From a warning to an exponent

Let \(S_j(n)=\sum_{i=0}^j \binom ni\) and \(S=S_{16}\). A new word moves a positive count past a binary capacity exactly at a power of two. The word is needed only if \(n>16\). By symmetry \(S(33)=2^{32}\). Below 33 in the unsaturated range, \(2^{n-1}<S(n)<2^n\). Above 33, \(S(n)\) increases strictly.

Write \(M_t=\operatorname{lcm}(1,\ldots,t)\), \(m=M_{32}\), \(M=M_{100}\), and \(A=\{0,\ldots,16,32\}\). Given a period P, the prime screen accepts an exponent b if there exists a single n with

$$ S(n) \equiv 2^b \pmod q $$

for every prime \(q>16\) satisfying \(2^P\equiv1\pmod q\). Every genuine equality passes. Conversely, every exponent with \(b\bmod P\in A\) passes. Use the exact row of that label, either the label itself or 33 for the label 32. The inherited theorem for \(m=144403552893600\) proves these are the only possible labels at that period.

## 2. Seventeen steps without enumerating the final period

Suppose we increase P to \(Pf\). Every prime used by the full screen at P remains available. The new candidates are

$$ r+Pi,\qquad r\in A,\quad 1\le i<f. $$

For each chosen prime \(q>16\), validate a period d for 2 modulo q and \(d\mid Pf\). The low base-q digit of n determines \(S(n)\bmod q\) since every lower index in its binomial sum is smaller than q. Thus q ordinary rows suffice. Store an image containing all their values. A candidate that maps to a missing value is impossible. We need only this direction to eliminate a candidate. The independent Pascal calculation also tests exact equality with the stored image.

The factors in order are

    37 41 43 47 7 53 59 61 2 67 71 73 79 3 83 89 97

The steps at 49, 64 and 81 supply the extra 7, 2 and 3. The table checks eliminate all \(18\sum(f-1)=16110\) new positions. The final period is

    69720375229712477164533808935312303556800

and Lean verifies that it equals \(M_{100}\). This multiplies the previous lower bound on the exponent by 482816203844264976316501038.

## 3. Keeping all columns together

Pascal gives \(S_j(n+1)=S_j(n)+S_{j-1}(n)\) for \(j>0\), with \(S_0=1\). Define

$$ P_k(n)=\sum_{j=0}^k B^j S_j(n). $$

The estimate \(S_j(n)\le(n+1)^j\) follows inductively by bounding the next binomial coefficient by \(n^j\). If \((n+1)^k<B\), the entire lower part \(P_k(n)\) fits below \(D=B^{k+1}\). For \(s=P_{k+1}(n)\), integer division by D reads the last column and \(s\bmod D=P_k(n)\). Consequently the next state is exactly

$$ s+B(s\bmod D). $$

We use \(k=15\), \(B=2^{210}\), \(q<2^{14}\). Only the lower sixteen slots must fit. The top slot is unrestricted. [Packed](Packed.lean) proves the identities. [ScanBlock](ScanBlock.lean) checks each consecutive block, including its starting row. Neither a measured speedup nor an external arithmetic oracle is used to justify a step.

## 4. Where the next hit could be

For a later hit the strict increase gives \(b>32\). Since \(b\bmod M\in A\), we must have \(b\ge M\). For \(n>33\), the terms up to 16 are increasing. Hence

$$ 16!\,2^b\le 17n^{16}. $$

Put \(t=M/16\). Since \(17\cdot 5^{16}<16!\), this forces \(n>5\cdot 2^t\). In particular the usual binary length of n is at least

    t + 3 = 4357523451857029822783363058457018972303

or at least 544690431482128727847920382307127371538 whole bytes. This bounds the size of any later hit from below. It supplies no finite upper stopping point for all rows.

## 5. A test can be essential now and dispensable later

Fix the old restriction \(b\bmod m\in A\). For each of the 171 listed panels, read the bit for \(2^{b\bmod d}\bmod q\) in its stored image. A subset is sufficient if passing its panels implies \(b\bmod M\in A\). This is a statement about those particular tests, even if we choose a subset using knowledge of the entire sequence.

[CarryMore](CarryMore.lean) allows **all** the surviving positions at a step to become the input for the next step. Omit both 739 and 821. At the second step eleven extra positions survive. Five remain after the third step and five remain at the end. [FiveMore](FiveMore.lean) proves that every survivor is in the final list and checks every listed reading. The five extras lie over old labels 0, 0, 2, 15 and 16. Each fails exactly the two omitted tests. All eighteen original labels pass everything.

[SingleFailures](SingleFailures.lean) provides 169 witnesses, one rejected by each other table alone. If any of these tables is absent, its witness defeats the rest. Therefore any sufficient set contains all 169 plus at least one from the pair. Either choice works. There are two minimum sets within this collection, both of size 170. Each stage alone needed all its listed tests in the original schedule. That last observation is checked by [finite enumeration](survey.py).

## 6. Eleven fixed, six adaptive

Once the screen passes, the divisors in this list give the same answers on b and its remainder because they divide M.

    2  3  4  5  7  8  9  11  13  16  32

The list separates the eighteen labels. Each entry is a prime power \(p^j\) with \(j\ge1\). Both \(p^{j-1}\) and \(p^j\) are allowed labels. Every divisor of the larger one except the number itself divides the smaller one. Thus every fixed list must contain all eleven, even if it can use arbitrary natural divisors. A single gcd reading \(\gcd(b,D)\) works exactly when their LCM, 1441440, divides D.

On the path for 1 each prime through 13 is compulsory by the same argument. No adaptive decision tree can have worst-case depth below six. [SixQuestions](SixQuestions.lean) exhibits a depth-six tree and checks the result at every leaf. The lower bound allows repeated and out-of-list questions. If arbitrary binary labels are available instead, five bits suffice by ordinary counting.

### Can the lower bound be blamed on tiny examples?

No. Pick a positive label r and any finite collection of questions. Add a sufficiently large multiple of M times the product of the nonzero divisors asked. All those divisibility answers, including any zero-divisor test, stay the same. The new exponent exceeds any chosen cutoff. For an adaptive tree, preserve only the questions on the actual path. The identical answers force the identical path.

For such an exponent b, start with the row for its label. Add a sufficiently large multiple of \(2^M-1\). This leaves the row unchanged modulo every prime used by the full screen. The resulting count can be made strictly larger than \(2^b\). [FarAway](FarAway.lean) uses that earlier construction to prove both minima even on these false leads, above every cutoff on both n and b. The result asks for the label of the supplied exponent. It does not license deriving a power equality from the label.

## 7. How many primes survive division?

Write \(b=at\), where \(17\le a\le100\) and \(a\ne32\). Since \(a\mid M\), the residue \(b\bmod M\) must also be divisible by a. Only zero works. Thus passing the full screen is equivalent to \(M/a\mid t\). Conversely \(t=M/a\) passes, so this price is sharp for the screen. For 32 the alternatives are \(t\equiv0,1\pmod{M/32}\).

More generally, suppose \(0<a\le N\), \(0<t\), and \(M_N\mid at\). If two primes \(p<q\le N\) were missing from t, a would need to contain both the highest power of p at most N and q. Multiplying this power by p already exceeds N. Multiplying by q also exceeds N, which is impossible. Hence t contains at least \(\pi(N)-1\) different primes. For \(N=100\) this gives 24. A prime disappears from \(M/a\) precisely when its entire highest power divides a. At \(a=17\) exactly 24 remain.

## Unresolved

These arguments constrain possible exponent families and identify what the chosen readings can recover. Every fixed period still admits arbitrarily late false leads. An unbounded chain of successful periods, or an independent exclusion of their repetitions, would be a different result.
