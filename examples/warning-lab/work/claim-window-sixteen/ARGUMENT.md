# When a count remembers its place

[Reader](index.html) · [Lean map](MAP.md)

## The two questions

For $n$ labeled runs and a swap allowance $k$, write $S_k(n)=\sum_{j=0}^k\binom nj$. The unguarded sender identifies every legal subset exactly. A guarded sender must use a distinct common warning for every overflow. We call a row a **hit** when the warning increases the minimum fixed width. In the earlier model this is equivalent to $n>k$ and $S_k(n)$ being a power of two.

A second reader gets only $S_k(n)\bmod 2^b$ and wants all subsequent readings $S_k(n+t)\bmod 2^b$, starting at $t=0$. The private state is anything the sender saves in addition to this public reading. No restriction on the encoder or decoder is used in the lower bounds. Throughout, $b$ is positive unless stated otherwise.

## 1. The one term that survives

Take $p=2^m$ and $0\le k<2p$. Define $R(n)=0$ when $k<p$ and $R(n)=S_{k-p}(n)$ otherwise. For each $s\ge0$, [Pulse](Pulse.lean) proves

$$S_k(n+p2^s)\equiv S_k(n)+2^sR(n)\pmod{2^{s+1}}.$$

Set $d=p2^s$. For $1\le j<2p$ with $j\ne p$, the index $j$ has fewer than $m$ factors of two. Since $j\binom dj=d\binom{d-1}{j-1}$, the coefficient $\binom dj$ is divisible by $2^{s+1}$. At $j=p$ the coefficient is $2^s\binom{d-1}{p-1}$. That last factor is odd. Indeed all the interior coefficients of row $d$ through $p-1$ are even, so Pascal's rule makes their adjacent parents equal modulo 2, starting with 1. This proves the formula at $n=0$. Induction using Pascal's rule for the partial sums proves it for every $n$.

For $p\le k<2p$, the response $S_{k-p}(n)$ has constant parity on $n=r+pt$. Apply the formula with $s=0$ to the smaller allowance $k-p<p$. Thus increasing $t$ by $2^s$ flips the next output bit exactly when $S_{k-p}(r)$ is odd, and preserves all lower bits either way.

## 2. Exactly which branches can be inverted?

On a fixed branch $n=r+pt$, [Column](Column.lean) proves that

$$ S_k(r+px)\equiv S_k(r+py)\pmod{2^b}
\quad\Longleftrightarrow\quad x\equiv y\pmod{2^b} $$

holds for all $x,y$ precisely when the response is odd. For an even response, $0$ and $2^{b-1}$ already collide. For an odd response, equality one digit farther forces an even number of jumps at the previous precision. Induction recovers all $b$ input bits.

For $k=p$ the response is $S_0(r)=1$ on every branch. [Inverse](Inverse.lean) constructs the decoder. Begin with $t=0$. If the low $s$ bits already agree, keep the current $t$ if the next bit matches. Otherwise add $2^s$. Exactly one choice is correct. After $b$ stages, $t$ is the unique solution in $[0,2^b)$. The implementation evaluates the count by the earlier proved recurrence **along_exact**, whose step divisor is always positive.

When $r=n\bmod p$ and the observed value is $y$, the reconstructed starting place modulo $p2^b$ is $r+p\,t$. This works for every $y\bmod 2^b$. Each such public reading is compatible with exactly $p$ starting places within that period.

## 3. Periods and future readings

Now take arbitrary $k\ge1$, with $p\le k<2p$. [Period](Period.lean) proves the exact law, on any late tail with cutoff $N$,

$$\big(\forall n\ge N,\ S_k(n+d)\equiv S_k(n)\pmod {2^b}\big)
\quad\Longleftrightarrow\quad p\,2^b\mid d.$$

The forward shift by $p2^b$ follows by dropping one bit in the first formula. If another shift is a period on a tail, it also works at row zero. Shift both observations far enough forward by a known period. If the other period were missing even one required factor of two, some multiple of it would be an odd multiple of $p2^{b-1}$. Modulo the known period, that is a half-period. At row zero the response is 1. The half-period flips the highest visible bit, a contradiction.

Consequently two starts have exactly the same future readings if and only if they agree modulo $p2^b$. The number of distinguishable futures is exactly $p2^b$. Without a public reading, the optimal state takes $m+b$ bits. This period statement includes all positive allowances.

There is a finite way to check an infinite future. [Handoff](Handoff.lean) proves that agreement at $k$ consecutive samples, starting now, suffices. Subtract adjacent samples via Pascal's rule to obtain agreement for $k-1$ samples in column $k-1$. Induction extends that agreement forever, and equal initial readings then propagate along column $k$. At precision one this length is sharp. The starts 1 and 2 agree for $k-1$ samples and split on the next sample. For sixteen swaps the split occurs when one count has reached 16 runs and the other has reached 17.

## 4. The exact cost of a private record

Given $b$ public bits, every private record has to distinguish at least $k$ possibilities in the worst case. In one complete period consider the starts

$$n=r+2pt,\qquad 1\le r\le k,\quad 0\le t<2^{b-1}.$$

They are distinct within the period. The public count is even at all of them, because $S_k(r)=2^r$ and $2p$ is a period for the lowest bit. Thus $k2^{b-1}$ different futures can use at most $2^{b-1}$ public readings. For a private record of $a$ bits, counting pairs gives $k\le2^a$. [Resume](Resume.lean) packages the pair into a single finite set and uses the previously proved injection bound.

At $k=p$, exactly $m$ private bits suffice by saving $n\bmod p$ and running the inverse. At every intervening $p<k<2p$, $m$ private bits fail. With one visible bit the latter cases require all $m+1$ standalone bits. When $b=0$, every future reading is zero and no state is needed.

## 5. Safe jumps at powers of two

A later hit at the same remainder modulo $p$ must agree with a reference row whose count is $2^a$ through exactly $a$ low count bits. The count strictly increases, so the later power has more trailing zeroes. By the branch equivalence the two run counts differ by a multiple of $2^{m+a}$ and not by a multiple of $2^{m+a+1}$. At the halfway row, $a=2p$. In each other remainder class choose $r$ in $2,\dots,p$ as the reference. There $a=r$. The [gap theorem](Gap.lean) follows. For every $k=p$, a hit is either $2p+1$ or at least $4p+2$.

More generally, start at $u>p$ and let $2^B$ be the first power of two at least $S_p(u)$. Every hit at or beyond $u$ has count divisible by $2^B$. For each $0\le j<p$, solve for the smallest $t\ge0$ with

$$S_p(u+j+pt)\equiv0\pmod{2^B}.$$

The inverse gives the least solution in each branch. The smallest of the $p$ run counts is the next jump. It never passes a hit and is equal to $u$ exactly at a hit. [Advance](Advance.lean) proves that iterating this rule decides whether any specified finite interval above the allowance contains a hit. There is no open-ended termination assumption.

At two swaps the path from 6 goes to 26 and then 90. The next jump stays at 90. [Controls16](Controls16.lean) proves the path and tests this genuine exception.

## 6. Sixteen swaps

At 33 runs, one subset in each complement pair has size at most 16. The count is $2^{32}$, so one overflow label needs a 33rd bit. For another hit the count must be at least $2^{33}$ and divisible by that power of two.

Each row of the following table uses one representative for each of the sixteen input remainders. At precision $B$, Lean checks that each representative is below $2^{B+4}$, has the stated input remainder, and has a count divisible by $2^B$. Section 2 proves that **every** number with such a count must match one of those sixteen representatives modulo $2^{B+4}$. A lower bound on the smallest representative is therefore a lower bound on the run count itself.

| Required zero bits | Lower bound on a later hit | How the next row is earned |
| ---: | ---: | --- |
| 33 | 2,881,672,198 | Its legal count exceeds $2^{440}$. |
| 440 | $2^{436}$ | The legal count there exceeds $2^{6800}$. |
| 6,800 | $2^{6800}$ | The legal count there exceeds $2^{8205}$. |
| 8,205 | $2^{8192}$ | The run count must also match one of sixteen endings modulo $2^{8209}$. |

Monotonicity and the power-of-two condition justify every transition. This uses 64 representatives and three size checks. For the first stage 2,881,672,198 is the true minimum and its count is not a power of two. The later thresholds deliberately use round lower bounds. The Python generator uses polynomial arithmetic to find witnesses quickly. [Table16](Table16.lean) and [Reach16](Reach16.lean) validate them through the count itself.

For sixteen or fewer runs every subset is legal, so the count is also a power of two but overflow cannot occur. The theorem **sixteen_below** states uniqueness at 33 for all $n<2^{8192}$. It makes no assertion that the remaining sixteen classes at unbounded $n$ are empty.
