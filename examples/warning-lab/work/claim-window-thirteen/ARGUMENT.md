# Why 27, and how high?

[Try the experiment](index.html) · [Guide](README.md) · [Lean map](MAP.md)

## The first answer never runs out

Write $S_k(n)=\sum_{j=0}^k \binom nj$. These are the possible sets of changed positions when the allowance is $k$. A message of width $b$ has $2^b$ possible labels. A separate warning costs another bit if and only if $k<n$ and the legal count is a power of two. The inequality matters because otherwise the warning cannot occur.

At $n=2k+1$, pair each subset with its complement. Exactly one has size at most $k$. Thus $S_k(2k+1)=2^{2k}$. If $k<n<2k+1$, the legal subsets account for strictly more than half and strictly less than all $2^n$ possibilities. There is no power of two in that open interval. So the **first** hit is always $2k+1$. At any hit the count is at least $2^{2k}$ by monotonicity. Being a power of two, it must be divisible by $2^{2k}$.

The question that gets difficult is whether the warning ever costs another bit **again**.

## Why 171 rows are enough for thirteen

For thirteen swaps the first hit is 27. The exact legal count is $2^{26}=67{,}108{,}864$. Adding the single warning takes the minimum width from 26 to 27 bits. The sender uses zero-based labels, so the warning has label 67,108,864.

The earlier odd-limit argument uses $D=1\cdot3\cdot5\cdot7\cdot9\cdot11\cdot13=135135$. Its weighted sum is $H=\sum_{j\ \mathrm{odd},\,j\le13}D/j=264207$, an odd number. Thus the old divisor bound for $n+1$ is $D\cdot 2^{\lfloor\log_2(12)\rfloor}=1081080$. Of its divisors, 234 are at least 28.

We can drop one copy of 3. Pair the binomial terms at indices $j-1,j$ for each odd $j$. Counting marked subsets gives

$$j\left(\binom{n}{j-1}+\binom{n}{j}\right)=(n+1)\binom{n}{j-1}.$$

Any common multiple of these odd indices clears every pair. In particular

$$L=\operatorname{lcm}(1,3,5,7,9,11,13)=45045,\qquad n+1\mid L S_{13}(n).$$

If $S_{13}(n)$ is a power of two, every odd factor of $n+1$ must be accounted for in $L$, with its full multiplicity. The old bound still limits the power of two to 8. Combine those two statements to obtain

$$n\ge27,\qquad n+1\mid 360360=8\cdot9\cdot5\cdot7\cdot11\cdot13.$$

There are exactly 171 such run counts. [ThirteenSwaps](ThirteenSwaps.lean) checks the length and absence of duplicates and [OddRows](OddRows.lean) proves coverage. One proof tests whether each exact count equals two raised to its integer base-two logarithm. Its list of hits is exactly $[27]$.

A second proof uses an earlier stopping point. Any hit has at least 26 trailing zeroes. Among the candidate rows the last two are

| Runs | Legal count modulo 2¹¹ | Legal count modulo 2¹² |
| ---: | ---: | ---: |
| 27 | 0 | 0 |
| 5,147 | 0 | 2,048 |

Every smaller suffix also collides. Every longer suffix contains the distinguishing bit. Thus comparing the low $b$ bits with the known count at 27 identifies that row among the candidates exactly when $b\ge12$. This concerns a particular observation of the legal count. No bound on arbitrary encodings is assumed here.

Reading the table in reverse, at 27 runs the only allowances that pay for a warning are zero and thirteen. At zero the empty subset is the sole legal answer.

## Does the smaller multiplier always work?

For each odd allowance $k=2m+1\ge3$ put

$$D=\prod_{j=0}^m(2j+1),\quad H=\sum_{j=0}^m\frac{D}{2j+1},\quad L=\operatorname{lcm}_{0\le j\le m}(2j+1).$$

The earlier **Odd.divisor** theorem supplies $n+1\mid D\,2^r$ for every hit, where $r=\lfloor\log_2(2m)\rfloor+v_2(H)$ and $v_2$ counts factors of two. For clarity, its key observation is that $D S_k(n)=(n+1)R(n)$, where $R(n)$ uses the same weights as $H$ but multiplies each by $\binom{n}{2j}$. If $2^{r+1}\mid n+1$, each even coefficient is 1 modulo $2^{v_2(H)+1}$ by the adjacent-pair identity, applied successively. Hence $R(n)$ has exactly $v_2(H)$ factors of two. At a hit its odd part divides $D$. Yet the term $D\binom n2/3$ already exceeds $D\,2^{v_2(H)}$ for $n\ge7$ and $n+1\ge2^{v_2(H)+1}$. This contradiction bounds the power of two.

The same pairing used at thirteen gives $n+1\mid L S_k(n)$. Combining it with that power-of-two bound gives $n+1\mid L\,2^r$. This new bound always divides the old one. The executable forms the LCM incrementally, produces factors of the bound and enumerates divisors by products of divisors of the factors. The equivalence **products_iff** does not assume those factors are prime. A final filter checks the legal count.

Consequently **winners_iff** proves one finite procedure correct for every such allowance and every run count. At $k=1$ the list would miss arbitrarily late hits because $S_1(n)=n+1$. The procedure explicitly needs $m>0$.

## Even skipping the beginning cannot rescue a bad multiplier

Fix $k$ and ask whether a constant $C>0$ can satisfy

$$n+1\mid C S_k(n)\qquad\text{for all }n\ge N.$$

The starting point $N$ may be arbitrarily large. The following argument concerns divisibility for the whole tail of rows. A test restricted to hits would be a different condition.

**First, any tail guarantee reaches all the way back.** Modulo $q$, the coefficients through column $k$ repeat after a shift of $q^k$. To see this, the zeroth column is constant. If a lower column has period $s$, Pascal's recurrence makes the change in the next column over $s$ steps constant modulo $q$. Taking $q$ such blocks makes the net change zero. The partial sums inherit the period. This period need not be minimal.

For a disputed row $n$ set $q=n+1$. Move forward by $Nq^{k+1}$. The new run count reaches the promised range, its successor is divisible by $q$, and its legal count agrees modulo $q$. So the divisibility test holds at $n$ too.

**For odd $k$, the exact condition is $L\mid C$.** Sufficiency follows by pairing. For necessity take each odd $j\le k$ and look at $n=j-1$. All subsets fit and $S_k(j-1)=2^{j-1}$. Since $j$ is odd, $j\mid C\,2^{j-1}$ forces $j\mid C$. All the required factors are therefore necessary, even for a guarantee that begins late.

**For even $k$ the only possible constant is zero.** Suppose $C>0$, set $q=C+1$ and take $n=q^{k+1}-1$. By periodicity every partial sum through column $k$ in row $n+1$ is 1 modulo $q$, as it is in row zero. One step earlier Pascal's recurrence forces the partial sums to alternate $1,0,1,0,\dots$ modulo $q$. Since $k$ is even this gives $S_k(n)\equiv1\pmod q$. So $C S_k(n)\equiv C\not\equiv0\pmod q$, while $q\mid n+1$. This contradicts the test. [OddMultiple](OddMultiple.lean) proves both directions for each parity.

The least-multiplier result concerns this exact identity. It does not assert that the full divisor bound is the smallest possible or that no other stopping rule can handle even allowances.

## How much has been classified?

The first hit exists for every allowance. Further hits are real, including 23 runs at three swaps. [ExtendedOdd](ExtendedOdd.lean) proves that every odd allowance from 5 through 27 has exactly one hit, for all natural run counts. The executable and Python agreed through 41 using the finite lists, with no extra hit in the larger examples. No claim of universal uniqueness follows from this finite batch.
