# How a seventh swap gives us a stopping rule

[Guide](../README.md) · [Seven swaps](SevenSwaps.lean) · [Bit readers](SevenReads.lean) · [Every odd limit from three](OddLimit.lean)

## Start with the question

Write $S_k(n)=\sum_{j=0}^k \binom nj$ for the number of legal replies, including the empty set. A single warning consumes one more bit precisely if $n>k$ and $S_k(n)$ is a power of two. The earlier theorems **power_iff** and **lower_half** also give $n\ge 2k+1$ in that case. Indeed, strictly above half the subsets and strictly below all of them, there is no power of two.

At $k=7$, $n=15$ gives exactly one legal subset per complementary pair. In numbers,

$$1+15+105+455+1365+3003+5005+6435=16384=2^{14}.$$

That proves existence. The rest of the argument establishes uniqueness.

## Why only 28 candidates remain

Write $C_j=\binom nj$ and $x=n+1$. Choose $j+1$ runs out of $n+1$ and mark one. Choosing the group first or the marked member first gives

$$(j+1)(C_j+C_{j+1})=x C_j.$$

Pair the eight terms as 0 with 1, 2 with 3, 4 with 5, and 6 with 7. Clear the denominators 1, 3, 5 and 7.

$$105S_7(n)=xR,\qquad R=105+35C_2+21C_4+15C_6.$$

If $S_7(n)$ is a power of two, the odd part of each factor on the right divides 105. We still need to control how many factors of two $x$ can contain. Expand in $x$, keeping the coefficients integral.

$$48R=x^6-21x^5+217x^4-1155x^3+3934x^2-6384x+8448.$$

Suppose $32\mid x$. Every nonconstant term vanishes modulo 512. In particular, $6384$ is divisible by 16. So $48R\equiv256\pmod{512}$, giving $3R\equiv16\pmod{32}$ and $R\equiv16\pmod{32}$. That last step uses the fact that 3 is odd.

Thus $R$ contains exactly four factors of two and its odd part divides 105. It follows that $R\le16\cdot105=1680$. But $n\ge15$ gives $35C_2\ge3675$ already. Contradiction.

Consequently $32\nmid x$, so $x$ contains at most four factors of two. Its odd part still divides 105. We have proved

$$\boxed{n+1\mid1680,\qquad n\ge15}.$$

The original run count was unbounded. There are now 28 candidates. Lean checks them by using the complementary divisor $d=1680/(n+1)$, which lies between 1 and 105. This is why a short finite calculation is conclusive.

## The last two rows

A power of two this large is divisible by 16,384. In particular, the binary places worth 512 and 2,048 must both be zero. Evaluating the count above shows that only two candidates meet that requirement.

| Runs | Number of legal subsets | Lowest twelve bits |
| ---: | ---: | :---: |
| 15 | 16,384 | 000000000000 |
| 41 | 27,840,518 | 000000000110 |

The second row has remainder 6 modulo 4,096. This excludes it and proves **seven_iff** for every natural n. If we ask only whether the sum is a power of two, the complete list is $n\le7$ or $n=15$. With seven or fewer runs a violation is impossible.

## How much of the count must a reader see?

Now tell the reader only that the row is one of the 28 candidates. Allow it to read individual binary positions of $S_7(n)$. Its task is to decide whether a warning costs an extra bit. Either the 2 or the 4 place can break the tie above, so three reads suffice.

To exclude every possible two-read strategy, follow the path that the strategy would take on fifteen. Let its two positions be $i$ and $j$. Even if $j$ depends on the first answer, that path fixes both positions.

The Lean proof exhibits ten losing candidates, with run counts 19, 20, 23, 27, 29, 39, 41, 47, 55 and 104. Their counts and the winning count are all below $2^{35}$. Positions at or above index 35 always read zero on this set. For every pair of positions from 0 through 35, Lean checks that one of those losing rows agrees with fifteen on both. It must therefore take the same path and get the same verdict. This contradicts correctness.

This is an exact worst-case cost for reading raw bits under that promise. If the reader knows n already, it can simply compare with fifteen. A sender that knows the verdict could send one Boolean. The original guarded message that has to identify the changes requires fifteen bits at fifteen runs.

## The general odd-limit theorem

For $k=2m+1\ge3$ put

$$D=\prod_{j=0}^m(2j+1),\qquad H=\sum_{j=0}^m\frac{D}{2j+1},\qquad
R=\sum_{j=0}^m\frac{D}{2j+1}\binom n{2j}.$$

Set $L=\lfloor\log_2(2m)\rfloor$ and let $v$ count the factors of two in $H$. All these quantities except $R$ are fixed by the swap limit alone. The same pairing gives $DS_k(n)=(n+1)R$.

**Claim.** Whenever the warning costs an extra bit,

$$n+1\mid D\,2^{L+v}.$$

Suppose instead that $2^{L+v+1}$ divides $n+1$. For each $0\le j<2m$, the multiplier $j+1$ in the marked-member identity supplies at most $L$ factors of two. Hence $C_j+C_{j+1}$ is zero modulo $2^{v+1}$. Starting with $C_0=1$, the even entries are all 1 modulo $2^{v+1}$. Therefore $R\equiv H\pmod{2^{v+1}}$ and $R$ contains exactly $v$ factors of two.

Since the odd part of $R$ divides $D$, this gives $R\le D2^v$. But $R\ge (D/3)\binom n2$ from the term $j=1$. We have $n\ge2k+1\ge7$ and $n+1\ge2^{v+1}$, so $n(n-1)/2>3\cdot2^v$. This contradicts the upper bound. Consequently $n+1$ has at most $L+v$ factors of two. Its odd part divides $D$, proving the claim.

The theorem **Odd.finite_test** gives both directions after adding the exact power test. Enumerate divisors of this fixed integer, subtract one, discard $n<2k+1$, then retain exactly the rows with $S_k(n)=2^{\lfloor\log_2 S_k(n)\rfloor}$. The rule supplies a finite search for each fixed odd limit. It does not classify the winners for all limits at once.

For seven, $D=105$, $H=176$, $L=2$ and $v=4$. The general bound uses 6,720 and leaves 44 rows. The special expansion above cuts that down to 1,680 and 28 rows.
