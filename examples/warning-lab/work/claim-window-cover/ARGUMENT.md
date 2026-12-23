# What can one reading tell you?

[Start here](README.md) · [Open the reader](index.html) · [Lean source map](MAP.md)

## 1. One meter, two questions

For a positive allowance $k$ the legal count is

$$S_k(n)=\sum_{j=0}^k\binom nj.$$

With fixed-width labels and a possible shared warning, the original paid-bit question is whether $n>k$ and $S_k(n)$ is a power of two. An observer sees only $S_k(n)\bmod 2^b$ for some $b\ge1$. We ask how many conditions on the low digits of $n$ describe the rows giving one reading $y$, and how much information recovers the future readings from there.

Put $m=\lfloor\log_2 k\rfloor$, $p=2^m$, $D=m+b$. The earlier trace theorem identifies two futures at positive precision exactly when their positions agree modulo $2^D$. This includes the present reading. The period contains $2^D$ distinct futures, some of which begin with the same value.

## 2. Keep just enough digits

An ending $(d,r)$ stands for $n\bmod 2^d=r$ with $0\le r<2^d$. It forces $y$ if every row with that ending has reading $y$. For any matching row, choose the least sufficient $d$. The full length $D$ always works.

Two such endings sharing a row must be equal. Otherwise the shorter one would make the longer one unnecessary. The resulting list covers the matches and is a smallest possible list of endings. To see this, any other exact list must cover one representative from each group. A single entry covering two representatives would force a common shorter ending for at least one of them. [Endings](Endings.lean) also proves that for each matching row a depth is sufficient exactly when it is at least the chosen minimum.

## 3. Why there are at most k

[Slice](Slice.lean) constructs a polynomial $F(X)=S_k(X)-y$ of degree at most $k$ over the 2-adic field. Its values at all natural numbers are checked from the marked-subset recurrence. Working over a field allows division by the small factorials. The relevant property of the 2-adic norm is

$$|z-x|_2\le 2^{-d}\quad\Longleftrightarrow\quad z\equiv x\pmod{2^d}.$$

So matching means $|F(x)|_2\le 2^{-b}$. Assume there are more than $k$ groups. Take their distinct representatives $x_i$ and choose an index $i$ minimizing

$$A_i=\prod_{j\ne i}|x_i-x_j|_2.$$

The representative $x_i$ has a least ending length $d\ge1$. A zero-digit ending is impossible since the counts at 0 and 1 are 1 and 2. No other representative agrees with $x_i$ on all $d$ digits. Every integer $z$ sharing just $d-1$ digits with $x_i$ therefore satisfies

$$|z-x_i|_2\le |x_i-x_j|_2\qquad(j\ne i).$$

The strong triangle inequality gives $|z-x_j|_2\le |x_i-x_j|_2$ for every $j\ne i$. The numerator of the Lagrange basis function for $i$ is bounded in norm by $A_i$. For any other index $j$, the numerator omits the factor at $j$ and includes the factor at $i$ instead. The displayed inequality bounds that replacement too. Every numerator is therefore bounded by $A_i$, while every denominator has norm at least $A_i$.

Each basis value has norm at most one. Interpolation recovers $F$ since we used more nodes than its degree. Every summand and therefore the sum has norm at most $2^{-b}$. All $z$ with the shorter ending are matches. This contradicts minimality.

The argument in [Interpolation](Interpolation.lean) works for any prime. [CoverBound](CoverBound.lean) applies it to binary endings. Nothing here bounds the number of rows inside a group by $k$.

## 4. A count hiding in the spelling of k

Look along one branch $n=r+pt$ with $0\le r<p$, and set $h=k-p$. The earlier Pascal identity gives

$$S_k(n+p2^s)\equiv S_k(n)+2^s S_h(r)\pmod{2^{s+1}}.$$

If $S_h(r)$ is odd, changing the next digit of $t$ changes the next reading digit. Exactly one $t\bmod 2^b$ gives each reading. Its last digit is necessary. When $S_h(r)$ is even, that last digit is unnecessary. Moreover $r\ne0$, because $S_h(0)=1$. At $t=0$ the count is $2^r$, even, and the shift at $s=0$ keeps every value on this branch even. [FullDepth](FullDepth.lean) and [DeepCount](DeepCount.lean) turn these facts into a bijection between the full-length endings of any chosen reading and the branches with odd response.

To count the latter, let $A(t,j)$ count odd values of $S_j(r)$ for $0\le r<2^t$ and $0\le j<2^t$. Start with $A(0,0)=1$. Pair $r$ with $r+2^t$ to advance one level.

- If $j<2^t$, the parities repeat. The count doubles.
- If $2^t\le j<2^{t+1}$, the first value is $2^r$. At $r>0$ it is even and the second parity is the response $S_{j-2^t}(r)\bmod2$. At $r=0$ the first is odd and the second even, again giving exactly the response. The count becomes $A(t,j-2^t)$.

Each zero in the specified binary width doubles the count. Each one simply passes it through. The leading bit of $k$ is one, so $A(m,h)=2^z$ for $z$ zero digits in the usual binary spelling of $k$. [ZeroPlaces](ZeroPlaces.lean) proves

$$2^z\ \le\ \text{number of endings for }y\ \le\ k.$$

Every reading has exactly $2^z$ full-length endings. Odd readings have only these. For $k=2^m$ both bounds coincide for every reading. The upper bound is sharp at arbitrarily large allowances.

## 5. Identifying the future

An ending $(d,r)$ has $D-d$ free digits inside a period. Its group has $2^{D-d}$ distinct futures. Given the reading, the exact number of states required is therefore

$$M_y=\sum_{(d,r)\text{ in the list}}2^{D-d}.$$

If two positions in that set share a private code, the decoder would have to return the same future for both. The trace theorem forbids this. Conversely assign distinct codes to the positions, use the current position modulo the period, and return the corresponding trace. Thus exactly those fixed widths $c$ with $2^c\ge M_y$ work. One width handling every possible public reading must satisfy this inequality for every $y$. [Prices](Prices.lean) proves both directions and recovers the earlier unrestricted public-reading contract.

For odd readings the private cost is exactly $z$ bits. In particular, allowances written entirely with ones need no private record in this case.

## 6. The six groups

At seven swaps, nine visible bits and a zero reading, $D=11$. [SevenAgain](SevenAgain.lean) gives this exact list.

| Run count condition | Sufficient digits | Distinct futures | Rejected example after removing a digit |
| --- | ---: | ---: | ---: |
| 15 modulo 16 | 4 | 128 | 7 |
| 23 modulo 64 | 6 | 32 | 55 |
| 134 modulo 1024 | 10 | 2 | 646 |
| 410 modulo 1024 | 10 | 2 | 922 |
| 453 modulo 1024 | 10 | 2 | 965 |
| 836 modulo 2048 | 11 | 1 | 1860 |

The last column witnesses necessity. For example, the row 7 agrees with 15 in its last three digits yet the reading is 128. A single test at 23 would have been misleading because it also ends in 111 and happens to read zero. [Certificate](Certificate.lean) checks the list against an entire period and checks the rejected witnesses before lifting it to all natural numbers.

Six choices fit in three bits. The 167 distinct futures require eight. The same observer looking at an odd output needs zero private bits, because seven is 111 in binary. The distinction matters in the warning search too. Divisibility alone cannot decide the original claim. At 15, 23 and 31 runs the counts divided by 512 are 32, 763 and 6,977 respectively. Only 15 buys a warning bit at this allowance.
