# Why a short repetition helps

[Result](README.md) · [Source map](MAP.md) · [Experiment](index.html)

## 1. First choose what needs a name

Fix a positive block length $q$. Suppose a test admits exactly the integer starts $l,\ldots,r$. One plan may choose any subset of them with successive starts at least $q$ apart. A reader who knows the plan can use

$$ \left\lfloor (x-l)/q \right\rfloor $$

as the name of a chosen start x. Two starts in the same slot would be less than q apart. The plan starting at l and taking steps of q fills all $\lfloor(r-l)/q\rfloor+1$ slots, so this many names are necessary in the worst case. Without the plan a common decoder needs $r-l+1$ names because every start can occur. The offset $x-l$ suffices.

Our test for a reduced fraction $a/q$ is

$$ 1\le q\le B,\qquad \left|qN/(d x^2)-a\right|\le 1/B. $$

For positive integers B, N, d, a and x this amounts to

$$ (Ba-1)d x^2\le BqN\le (Ba+1)d x^2. $$

This is an interval test. Check both proposed ends and rule out their outside neighbors to certify the entire interval. The [exact price](SeventeenBlocks.lean) applies to any such witness. At $B=42,q=17,a=7,d=1,N=2\,972\,620\,476$ the test accepts 84,822 through 85,110. All 17 plans

$$ x=84822+i+17j,\qquad i\text{ fixed},\quad 0\le i,j<17 $$

are legal selections of disjoint blocks in $[84822,85127)$. This proves the two exact costs, five and nine bits. The plans need not be outputs of one particular greedy algorithm.

## 2. The warning to be priced

Let $S=\sum_{j=0}^k\binom nj$ count allowed labeled subsets. At $n\le k$ there is no overflow. At $n>k$ adding one shared warning changes the width precisely when $S=2^b$ for an integer $b\ge0$. The halfway case $n=2k+1$ follows by complementation.

For a second hit with $k>0$ the earlier estimates give $n>3k$ and $k^2<2^{46}n$. This improves to $k^2<256n$ if either $k\ge2^{279}$ or $n\ge2^{511}$. We work first in the large range. Set

$$ A=2^s,\quad u=s+8,\quad W=2^u=256A,\quad W^{84}\le k<(2W)^{84}. $$

Suppose $n<(Ak)^2$. Let $L$ be the bit length of $n$. Since $k^2<256n$ we have $168u<8+L$. In particular $L\ge1280$. Also $L\le338u\le256W$, using $2W\le W^2$. The aim is to bound the prime powers in $C=\binom nk$ so tightly that C cannot reach its elementary lower bound.

Take a prime $p>k$ dividing C. Write $n=jp+r$ with $0\le r<p$. Reduction of the binomial coefficients modulo p gives $r<k$ and $S\equiv2^r\bmod p$. Hence the order of 2 modulo p divides both $p-1$ and $n-b-j$, since $n-b-j=r-b+j(p-1)$. The earlier power argument gives $b+\lfloor n/k\rfloor<n$, ensuring positivity. The new proof works from just these readings and size conditions. The [witness theorem](ShortThreshold.lean) also produces an incompatible prime reading for a proposed exponent satisfying the size condition in the excluded region.

Split the primes using

$$ P=k\lfloor L/256\rfloor,\quad h=3s+22,\quad Q=P2^h,\quad J=X=\lfloor n/Q\rfloor,\quad Y=\lfloor n/P\rfloor+1. $$

Each middle prime $P<p\le Q$ dividing C has $X\le j<Y$ and

$$ (n-k)/j<p\le n/j. $$

## 3. How to count the blocks actually used

For either endpoint $N=n$ or $n-k$ and a positive modulus d put $f_N(x)=2\{N/(dx)\}-1$, where braces denote fractional part. At integers the value is −1. For each j, twice the error in counting multiples of d in the interval above, relative to $k/(dj)$, equals $f_{n-k}(j)-f_n(j)$.

At each start x, pigeonholing $B+1$ multiples of $N/(dx^2)$ and reducing the fraction gives a slope as in Section 1. Whenever $B^3N\le dX^3$, the earlier block lemma gives

$$ \left|\sum_{t=0}^{q-1} f_N(x+t)\right|\le 9. $$

Here is the mechanism. The difference between $qN/(d(x+t))+at$ and $qN/(dx)$ has magnitude at most two. The linear error costs at most $t/B$ and the curvature term costs at most $qNt^2/(dx^3)$. The integers $q\lfloor N/(d(x+t))\rfloor+at$ are distinct modulo q. Lower bounds on the sums of q distinct unit-spaced offsets measured from either end of their possible interval give the stated error bound, including crossings of an integer.

The [sweep](WholeBlocks.lean) takes all q positions even when q is small. It stops with fewer than B positions left. Suppose two selected starts $x<y$ share the same reduced slope. Then

$$ Ba(y^2-x^2)\le x^2+y^2,\qquad Ba(y-x)\le2Y. $$

The **a** stays in the denominator. Section 1 supplies the second saving, **q**, because selected blocks cannot overlap. Each pair therefore occurs at most $1+\lfloor 2Y/(Baq)\rfloor$ times. Let $1\le a\le V$, $B<2^i$ and $V<2^j$ with i, j now bit bounds. Summing inverse powers of the two indices in dyadic groups gives the [total price](RepeatCost.lean)

$$ \left|\sum_{X\le x<Y} f_N(x)\right|\le 9\left(BV+ij\lfloor2Y/B\rfloor\right)+B. $$

The earlier method could charge an entire region of candidate starts even if it used very few of them.

### Check the scales

Take $z=W^9$, $E=(2(9u+1)z)^2$, $d\le z^2$, $B=4W^{22}$, $V=W^{36}$, $i=22u+3$ and $j=36u+1$. The [frame bounds](SieveFrame.lean) give

$$ k\le W^5 X,\qquad 262144Y\le W^2k,\qquad k^2\le512N,\qquad N\le W^2 k^2. $$

Thus $W^{15}B^3N\le64W^{83}k^2\le k^3\le W^{15}X^3$, so curvature is covered. Also $dY^2<BN$ and $(B+1)N\le VdX^2$, which keep the numerator in the stated range.

Multiplying the total price by E costs at most k. The fixed part uses $E\le W^{20}$ and $9BV+B\le40W^{58}$. For the varying part, $16u^4\le W^2$ gives $36(2(9u+1))^2ij\le4\cdot262144 W^2$. With the bound for Y this pays for the remaining half. [Scale calculations](SweepScale.lean) · [All endpoints](TotalReading.lean).

The absolute error of the **combined** multiple count over all intervals is therefore at most $k/E$ for each modulus up to $z^2$. Individual intervals can have larger errors.

## 4. The middle primes

Define a rational weight using the Möbius function $\mu$ and Euler totient $\varphi$,

$$
M=\sum_{i=1}^z\frac{\mu(i)^2}{\varphi(i)},\qquad
w(a)=\sum_{\substack{1\le i\le z\\a\mid i}}\frac{\mu(i)\mu(i/a)}{\varphi(i)},\qquad
F(x)=\sum_{\substack{1\le a\le z\\a\mid x}}a w(a).
$$

Every prime above z has $F(p)=M$. The [main coefficient](TotientPanel.lean) in the sum of squares is exact,

$$
\sum_{a,c\le z}w(a)w(c)\gcd(a,c)
=\sum_{d\le z}\varphi(d)\left(\sum_{d\mid a,\ a\le z}w(a)\right)^2
=\sum_{d\le z}\frac{\mu(d)^2}{\varphi(d)}=M.
$$

The first equality expands the gcd as a sum of totients. For the next one, the sum of $\mu(i/a)$ over $d\mid a\mid i$ vanishes unless $d=i$. All indices start at one.

Two estimates keep the cost small.

1. **Mass.** Group the integers $i\le z$ by the product d of their distinct prime factors. Put $m=d^{z+1}$. Each i in this group divides m, and $d\mid i$. The values $m/i$ are distinct divisors of $d^z$. Consequently $\varphi(m)\sum 1/i\le\sum\varphi(m/i)\le d^z$, using $\varphi(m)\le i\varphi(m/i)$. Since $\varphi(m)=d^z\varphi(d)$, each group contributes at most $1/\varphi(d)$. Only squarefree d occur. Thus M dominates the harmonic sum through z. Pairing opposite terms in each dyadic group gives at least $2/3$ per group, so $M\ge6u=2(h+2)$. [SquarefreePrice](SquarefreePrice.lean).
2. **Absolute error.** Each squarefree i contributes at most $\sigma(i)/\varphi(i)$ to $\sum|a w(a)|$, where $\sigma$ sums divisors. For odd primes $p+1\le2(p-1)$, and a factor of two covers the prime 2. Multiplying gives $\sigma(i)/\varphi(i)\le2\tau(i)$ where $\tau$ counts divisors. Counting all divisor pairs below z gives $\sum|a w(a)|\le2(9u+1)z=\sqrt E$. [DivisorRate](DivisorRate.lean) · [ActualCost](ActualCost.lean).

Now sum $F(x)^2$ over the intervals from Section 2. Each pair of divisors uses a modulus $\operatorname{lcm}(a,c)\le z^2$. The combined error bound from Section 3 makes the total error at most $k(\sum|a w(a)|)^2/E\le k$. The main term is $M\sum_{X\le j<Y}k/j\le M(h+1)k$ because $Y\le2^{h+1}X$. If R is the number of middle primes dividing C, nonnegativity yields

$$ R M^2\le M(h+1)k+k,\qquad 2R\le k. $$

This allows extra composite numbers and counts endpoints with their correct multiplicity. [Score](Score.lean) · [Primes](Primes.lean).

## 5. Two uses of separation

**Repeated primes.** Here $128^3 n\le k^3$. If $p>k$ contributes twice to C, the carries at $p$ and $p^2$ require $n\bmod p^2<k$. Equivalently a multiple of $p^2$ lies among $n-k+1,\ldots,n$. Its quotient $\lfloor n/p^2\rfloor$ is positive and less than $A^2$. Two such primes cannot use the same quotient, since their squares differ by more than k. There are at most $A^2$ repeats. Since $Q\le2^{\lfloor5L/8\rfloor}$, we pay only $\lfloor5L/8\rfloor$ bits per middle prime and allow L more for each repeat. [Twice](Twice.lean) · [PowerCost](PowerCost.lean).

**Factor pairs.** For primes above Q, put $M_0=n-b$. Choose $T_0$ bounding every divisor count through n with $T_0^5\le29^5 n$, as in the earlier divisor estimate, and set $D=4L^2T_0$. The product of the distinct primes of order at most D divides $\prod_{i=1}^D(2^i-1)$. Their contribution including repeats is at most $2^{2\triangle(D)}$, where $\triangle(D)=D(D+1)/2\le k$. For the latter inequality use $L\le W^3$, $4,29\le W$, $n\le W^2 k^2$. They give $D^{10}\le W^{84}k^4\le k^5$.

For order $d>D$ at a given j, the remainder r lies in $[0,k)$ and is fixed modulo $jd$ because $p\equiv1\bmod d$. It determines p. Since $d\mid M_0-j$, the number of such primes is at most

$$ F_*=\sum_{j=1}^J\tau(M_0-j)\left(1+\left\lfloor\frac{k}{j(D+1)}\right\rfloor\right). $$

To bound the term with 1, count pairs $x\le y$ with $M_0-J\le xy<M_0$, then double. Small $x\le k/128$ cost at most $LJ+\lfloor k/128\rfloor$. For larger x we have $x>J$, so $y=\lfloor(M_0-1)/x\rfloor$ is forced, and y decreases strictly as x increases.

Suppose a later pair is $(x+v,y-w)$ where $1\le v\le U=128A$. The earlier height estimate gives $1\le w\le V_*=2^{21}A^3$. Its product change is $g=vy-w(x+v)$ and $-J<g<J$. For fixed v and w, increasing x by at least one decreases g by at least $v+w$. Therefore $\lfloor(J+g)/w\rfloor$ already distinguishes the starts. We only need $1+\lfloor2J/w\rfloor$ slots per pair of differences.

Taking $i_*=22+3s$ so $V_*<2^{i_*}$, the count of starts with a close successor is at most $U(V_*+2i_*J)$. The others are more than U apart, giving at most $\lfloor Ak/U\rfloor+1$. This replaces a term proportional to $UV_*J$.

Since $512P\ge Lk$ and $2^h=512A^2\cdot8192A$, we have $8192ALJ\le k$. With $L\ge8i_*$ and $256UV_*\le k$, this gives $128U(V_*+2i_*J)\le k$. Combining the terms proves $\sum\tau(M_0-j)\le10k/128$. The remaining part of $F_*$ costs at most $T_0 L\lfloor k/(D+1)\rfloor\le k/(4L)$. Thus $512F_*\le41k$. [StepSpacing](StepSpacing.lean) · [CountAgain](CountAgain.lean) · [NewTail](NewTail.lean).

## 6. Why 42 appears

Every full prime power in C is at most n. The primes up to $k/128$ cost at most $L\lfloor k/128\rfloor$. For the rest up to P, each exponent is at most two and squaring the bound $2^{2P}$ for the primorial suffices. Adding the middle and outer groups gives $C\le 2^e$ with

$$
e\le L\lfloor k/128\rfloor+4P+LA^2+\lfloor5L/8\rfloor R+2\triangle(D)+LF_*
\le\frac{216}{512}Lk.
$$

The six contributions in units of $Lk/512$ cost at most 4, 8, 1, 160, 2 and 41. In the other direction $k^2<256n$ and $L\ge1280$ imply $n\ge k\,2^{\lfloor29L/64\rfloor+3}$. The elementary bound $C\ge\lfloor n/k\rfloor^k$ would require $e>(232/512)Lk$. This contradicts the upper bound. [FourBills](FourBills.lean).

Any $k\ge2^{672}$ lies in a band with $2^{84(s+8)}\le k<2^{84(s+9)}$. Thus every second hit satisfies $n\ge(2^s k)^2$. Larger bands only increase s. Multiplying the strict upper bound on k by $k^{84}$ gives

$$ k^{85}<(2^{18}(2^sk)^2)^{42}\le(2^{18}n)^{42}. $$

The 42 comes from halving the band exponent 84. For $k<2^{672}$ the earlier bound $k^2<2^8 n$, when available, gives the analogous exponent $8+672/42=24$. For $k<2^{279}$ use $279<7\cdot42$ and $k^2<2^{46}n$ to get 53. [ShortThreshold](ShortThreshold.lean) · [OneOver42](OneOver42.lean).

For a positive integer multiplier t, choose $s=\lfloor\log_2(t)/2\rfloor+1$. Then $t<4^s$ and the only case left to classify through $tk^2$ outside halfway has $k<2^{84(s+8)}$. This is a finite reduction, still very large. [SmallRecord](SmallRecord.lean).

## Unresolved

The lower bound grows faster than a square. It leaves open how late an actual hit can occur. The constants above are choices in the proof. No claim of optimality is needed for the exclusion.
