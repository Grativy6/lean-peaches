# One rejected remainder can discard a whole branch

[Guide](README.md) · [Reader](index.html) · [Lean map](MAP.md)

## 1. The target changes as you advance

Let $S_k(n)=\sum_{j=0}^k\binom nj$ be the number of legal subsets. For $n>k$, an extra answer raises the minimum width if and only if $S_k(n)$ is a power of two. At $n=2k+1$ every subset has a complement on the other side of the limit, so exactly $2^{2k}$ subsets are legal. Earlier rows cannot be hits. This reuses the prior **halfway**, **lower_half** and **power_iff** results.

Take a current run count $u>k>0$. Let $b$ be the smallest integer with $S_k(u)\le 2^b$. A later hit would have to be a power of two at least that large. In particular its count must be divisible by $2^b$.

We can therefore jump to the least $n\ge u$ with $2^b\mid S_k(n)$. We have to show that such a row exists, that the search covers it and that the move never skips a hit. Existence of a divisible count does not promise another power of two.

## 2. Why one period is enough

Write $p=2^m$ with $p\le k<2p$. Previous work showed that the low $b$ digits repeat with period $P=p2^b$. It also showed that on the branch $n=pt$, the map from $t\bmod 2^b$ to the low $b$ digits is invertible. Here is why that branch is special.

$$S_k(n+p2^s)\equiv S_k(n)+2^s S_{k-p}(n)\pmod{2^{s+1}}.$$

This follows from Pascal addition. Among the positive indices $j\le k$ only $j=p$ can supply enough factors of two to cancel the entire power $p$ in $j\binom{p2^s}j=p2^s\binom{p2^s-1}{j-1}$. The other terms vanish at this precision. At $j=p$ the remaining binomial factor is odd by Pascal's rule. This gives the formula at zero. The recurrence carries it to every row.

The smaller sum on the right is odd at zero and its parity repeats every $p$ rows. On this branch, a jump by $p2^s$ flips exactly the next visible digit and preserves the lower ones. Choosing the digits in turn supplies a row with all $b$ visible digits zero. By periodicity, every interval $[u,u+P)$ contains such a row. [AnyLimit](AnyLimit.lean) proves this even when other branches lose information.

## 3. Why branch rejection is sound

Write $n=u+x$. For $u\ge k$ we use the polynomial

$$F(x)=k!\,S_k(u+x).$$

It has nonnegative integer coefficients. [Binomial](Binomial.lean) builds it without division by maintaining two polynomials. At stage $j$ they equal $j!S_j(u+x)$ and $j!\binom{u+x}j$. Start with 1 and 1. Multiply the second by $u-j+x$, then add this new second polynomial to $j+1$ times the old first polynomial. Every step uses $j<u$.

To test the divisibility in Section 1, take $M=k!2^b$. Then $M\mid F(x)$ is exactly $2^b\mid S_k(u+x)$, by cancellation of the positive factorial.

Each node represents an entire class $x=r+2^t y$, where the lowest $t$ bits are already fixed. The polynomial there is congruent modulo $M$ to

$$A(y)=a_0+a_1y+\cdots+a_dy^d.$$

Take $g=\gcd(M,a_1,\ldots,a_d)$. The nonconstant terms and $M$ are multiples of $g$. If $g$ fails to divide $a_0$, then **no remaining digits can repair this node**. For example, $3+2y+4y^2$ cannot be zero modulo 8 because every value is odd.

Otherwise split into the two substitutions $A(2y)$ and $A(1+2y)$. Reduce coefficients modulo $M$ and trim leading zeroes. This preserves every required remainder. After all $m+b$ bits, test the constant at $y=0$ directly.

[Branches](Branches.lean) proves that for every polynomial, modulus and depth $d$, the returned list contains $x$ exactly when $x<2^d$ and the modulus divides the polynomial value. The proof is by induction on depth. The branches partition the offsets by parity. No completeness assumption about the early rejection test is necessary. Passing it just allows more work.

## 4. When the jump stops

Call the earliest eligible row $J(k,u)$. Section 2 gives a witness in the interval. Section 3 establishes exact coverage. We take the minimum. [AnyJump](AnyJump.lean) proves

- $u\le J(k,u)<u+P$.
- Every hit $n\ge u$ satisfies $J(k,u)\le n$.
- $J(k,u)=u$ if and only if $u$ is a hit.
- For a power-of-two allowance the answer agrees with the earlier inverse algorithm.

For the fixed-point direction, $2^b$ divides the positive count and is at least the count, so equality is forced. Unless we have found a hit, each step increases the row by at least one. For a finite upper limit $v$, a hit exists in $[u,v]$ exactly when the row after $v-u+1$ jumps is still at most $v$. This gives a decision procedure on every finite interval. Iteration can stop early at a fixed point or once it passes $v$.

| Allowance | Start just after halfway | First eligible row | What follows |
| ---: | ---: | ---: | --- |
| 2 | 6 | 26 | The next jump is 90 and the jump there stays at 90. |
| 3 | 8 | 23 | The jump stays at 23. |
| 13 | 28 | 25,974,407 | The first jump already passes the odd cutoff of 360,360. |
| 14 | 30 | 134,217,757 | This is a divisibility candidate only. |
| 16 | 34 | 2,881,672,198 | Agrees with the inverse used for sixteen. |

See [Examples](Examples.lean) for the controls and [the exported sample rows](jump-rows.txt) for the browser comparisons.

## 5. Closing an entire odd column

For odd $k\ge3$ the earlier **Odd.compact_divisor** theorem forces every hit to have $n+1\mid D$. To compute $D$, take the odd indices from 1 through $k$, their product $C$, their least common multiple $L$, and $H=\sum_{j\text{ odd}} C/j$. Then

$$D=L\,2^{\lfloor\log_2(k-1)\rfloor+v_2(H)}.$$

The odd proof pairs sizes 0 and 1, 2 and 3, and so on. The pair ending in $j$ sums to $\binom{n+1}j$, making $L S_k(n)$ divisible by $n+1$. An additional valuation argument gives the stated bound on the power of two. Both are proved in the included prerequisites.

For each odd allowance take the first row $u=2k+2$ after halfway. Any later hit has count divisible by $2^{2k+1}$ by strict growth beyond the halfway power. The odd scan uses the smaller modulus

$$M=\gcd(k!,2^k)\,2^{2k+1}.$$

It is enough that this be a **necessary** condition. A separate test checks actual powers. A depth of $\lfloor\log_2 D\rfloor+1$ covers an interval starting at $u$ that reaches at least $D$. The interval can overshoot the cutoff. The final test removes any spurious candidate. Thus

$$\operatorname{Extra}(n,k)\quad\Longleftrightarrow\quad n=2k+1\quad\text{or}\quad n\text{ is in the returned later list}.$$

This equivalence is [proved for all odd allowances of at least three](Binomial.lean). [Through41](Through41.lean) additionally checks the specific lists in the kernel. At 3 the later list is exactly $[23]$. At each odd allowance from 5 through 41 the later list is empty.

## 6. The wider experiment

[Explore](Explore.lean) runs the same finite procedure at 128 odd allowances from 3 through 257. A [second computation](crosscheck.py) forms the polynomial about zero, keeps only the desired interval, and divides out common powers of two on each branch. It evaluates a surviving count independently using the odd-index terms in row $n+1$. Both programs agree on the depths, numbers of survivors and all later hits. The Python version also checks the complete pre-filter lists at 3 through 13 directly.

Across these 128 intervals the Python traversal visited 8,071,740 nodes. Only 23 rows reached the final exact tests. The sole later hit in this calculation was 23 runs with three swaps allowed. These two 23s describe different counts. The executable evidence beyond allowance 41 is separate from the kernel's specific list equalities. The odd theorem does not settle all higher allowances at once.
