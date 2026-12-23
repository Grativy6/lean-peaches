# The cost of asking for the next digit

[Run the example](index.html) · [Reader guide](README.md) · [Lean replay](MAP.md)

## 1. What the receiver is promised

The count at row $n$ is $S_k(n)=\sum_{j=0}^k\binom nj$. Keep the last $b\ge1$ bits and call the resulting reading $y$. A restart must reproduce the reading at this row and every subsequent row at that precision. Here $k>0$.

Put $m=\lfloor\log_2 k\rfloor$ and $Q=2^{m+b}$. The earlier trace theorem says two starting rows have identical futures exactly when they are congruent modulo $Q$. Define

$$R_b(y)=\#\{n:0\le n<Q,\ S_k(n)\equiv y\pmod{2^b}\}.$$

Given this public reading, a private restart record of width $c$ is sufficient exactly when $R_b(y)\le2^c$. The lower bound follows because the receiver must distinguish the different futures. Assigning each compatible position its own code suffices. [Price](Price.lean) applies the earlier result directly.

## 2. When the period doubles

At precision $b+1$ the period is $2Q$. Each position $n$ in the old period has two extensions, $n$ and $n+Q$. Both preserve the old reading. For $0\le y<2^b$, the new reading can be $y$ or $y+2^b$. Thus

$$R_{b+1}(y)+R_{b+1}(y+2^b)=2R_b(y).$$

[Plateau](Plateau.lean) proves the identity. Either child can have up to twice the old number of futures. Neither needs more than one additional bit. At least one child costs as much as the old reading. This is a comparison of private record widths as the promise of what must be recovered grows.

Which old positions can send one extension each way? Pascal addition gives

$$S_k(n+Q)\equiv S_k(n)+2^b S_{k-2^m}(n)\pmod{2^{b+1}}.$$

The extensions disagree exactly when the smaller count on the right is odd. For every old reading the earlier full-depth theorem counts precisely those positions. Write $z$ for the number of zero digits in the binary spelling of $k$ without leading zeroes. Exactly $2^z$ old positions split.

If $L_b(w)$ counts old positions whose extensions both give the refined reading $w$, then [ForkFlow](ForkFlow.lean) proves

$$R_{b+1}(w)=2^z+2L_b(w).$$

In particular, the two sides have the same parity. Their shared contribution depends only on the allowance.

## 3. The counterintuitive case

At $k=14$, the spelling 1110 supplies one zero, hence two mixed positions. At $b=11$ and $y=0$, [Twelfth](Twelfth.lean) gives the exact transfer.

| Old positions | Number | New futures showing 0 | New futures showing 2048 |
| --- | ---: | ---: | ---: |
| Both show 0 | 29 | 58 | 0 |
| One of each | 2 | 2 | 2 |
| Both show 2048 | 93 | 0 | 186 |
| Total | 124 | 60 | 188 |

For example, 10,248 and 26,632 differ by 16,384 runs. They give identical eleven-bit readings forever. The twelfth digit separates them immediately. A known twelfth digit can raise the required private price from seven bits to eight because the receiver must now supply twelve digits throughout the future. The old seven-bit code still works for the old task.

## 4. How a finite tree proves an infinite statement

Fix a target $y$ at precision $B$. We want one answer for **every** precision $b\ge B$ and every $x$ reducing to $y$ at $B$ bits. Split rows according to the low $m$ bits and then add one digit at a time. A branch with base $r$ and depth $a$ represents

$$n=r+2^{m+a}t,\qquad 0\le t<2^{b-a}.$$

The branch has two readings $A=S_k(r)$ and $A+D=S_k(r+2^{m+a})$. The earlier straight-line guarantee is

$$S_k(n)\equiv A+Dt\pmod{2^{2a+2}}.$$

The tree has two ways to finish a branch without examining further digits.

1. If for some $v\le\min(B,2a+2)$ the slope is a multiple of $2^v$ but $A$ disagrees with $y$ in those $v$ digits, the contribution is zero forever.
2. If $D$ has exactly $v$ factors of two, $a\le v\le B$ and $v\le2a$, the stable-slope theorem applies. If the first $v$ digits match, exactly one remainder of $t$ modulo $2^{b-v}$ produces the specified reading. It occurs $2^{v-a}$ times. This number is independent of $b$ and of every higher digit. If the low digits disagree, there are no matches.

Otherwise split the step numbers by parity. If the budget runs out first, the procedure returns no certificate. There is no inference from failure. [Census](Census.lean) proves the branch sizes. [Permanent](Permanent.lean) verifies both exits, combines the answers and checks the proposed slope depth at use.

Suppose we want the stable region to include every reading divisible by $2^J$, for some $J\le B$. Check every one of the $2^{B-J}$ compatible residues at $B$ and require the same final count $c$. The tree already gives the result for all $b\ge B$. To come back down one digit, if both children have count $c$, the transfer law gives $2R_b(y)=c+c$. Repeat until $J$. This proves the constant count at every precision starting at $J$.

To check minimality when $J>1$, [AtLength](AtLength.lean) computes $R_{J-1}(0)$ by a separate finite procedure. Each example has $R_{J-1}(0)\ne c$. No earlier threshold can therefore cover all future refinements. The least positive threshold is one when the property holds from the first digit.

## 5. All higher digits are free to vary

For each concrete allowance below, [ExamplesStable](ExamplesStable.lean) proves the least positive $J$, the exact count $c$ for all readings divisible by $2^J$ and all $b\ge J$. The last column is the finite proof depth used. It can be larger than $J$. The private bit price is the least $u$ satisfying $c\le2^u$.

| k | First J | Futures c | Private bits | Proof depth B |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 0 | 1 |
| 2 | 1 | 2 | 1 | 1 |
| 3 | 6 | 17 | 5 | 6 |
| 4 | 1 | 4 | 2 | 1 |
| 5 | 3 | 12 | 4 | 4 |
| 6 | 4 | 14 | 4 | 4 |
| 7 | 9 | 167 | 8 | 12 |
| 8 | 1 | 8 | 3 | 1 |
| 9 | 4 | 28 | 5 | 6 |
| 10 | 5 | 40 | 6 | 6 |
| 11 | 16 | 2,160 | 12 | 20 |
| 12 | 4 | 24 | 5 | 4 |
| 13 | 6 | 68 | 7 | 8 |
| 14 | 12 | 60 | 6 | 12 |
| 15 | 12 | 1,391 | 11 | 18 |
| 16 | 1 | 16 | 4 | 1 |
| 17 | 5 | 64 | 6 | 8 |
| 18 | 10 | 168 | 8 | 12 |

At seven swaps the tree checks all eight twelve-bit readings that end in nine zeroes. Each has 167 possible futures at every finer precision. Three applications of the transfer law recover the sharp nine-digit threshold. At eleven swaps sixteen twenty-bit readings fix the answer from sixteen digits onward.

The table classifies the indicated observation question for those 18 allowances. It does not settle existence of warning-bit hits in the remaining unbounded cases.
