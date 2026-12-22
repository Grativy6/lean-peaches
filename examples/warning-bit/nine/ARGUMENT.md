# Why nineteen stands alone

[Experiment](../index.html#puzzle) · [Classification](NineSwaps.lean) · [Three reads or four?](NineReads.lean) · [Proof map](../MAP.md)

An ordered list of $n$ labeled runs is shared by the sender and the reader. Each run contributes one binary decision. Up to nine changed positions must be named exactly. Any larger subset may share one warning. Let

$$S(n)=\sum_{j=0}^9\binom nj.$$

The earlier width theorem says that the warning needs another bit exactly when a tenth change is possible and $S(n)$ is a power of two.

## Why nineteen works

Pair every subset with its complement. On nineteen runs exactly one of the two has size at most nine. There are $2^{19}$ total subsets, so the number of legal replies is

$$
1+19+171+969+3876+11628+27132+50388+75582+92378=262144=2^{18}.
$$

Every eighteen-bit label is occupied. The separate warning needs a nineteenth bit. The Lean theorem **nineteen_prices** proves both the lower bound and attainability for arbitrary senders and receivers in the model. **tenth_swap** checks that a violation is actually sent and read as a warning, with zero-based label 262,144.

## Why we can stop looking

Put $C_j=\binom nj$. Counting marked subsets gives $(j+1)(C_j+C_{j+1})=(n+1)C_j$. Pair the ten terms as $0,1$ through $8,9$ and clear the odd denominators.

$$945S(n)=(n+1)R,\qquad R=945+315C_2+189C_4+135C_6+105C_8.$$

If $S(n)$ is a power of two then the odd part of each factor on the right divides 945. A possible winner has $n\ge19$ by complementation. For $9<n<19$ the sum is strictly between $2^{n-1}$ and $2^n$.

Suppose $16\mid n+1$. For $j=0,\dots,7$ the multiplier $j+1$ supplies at most three factors of two. By the marked-subset identity each adjacent sum $C_j+C_{j+1}$ is even. Starting from $C_0=1$, every coefficient through $C_8$ must be odd. Then $R$ is a sum of five odd terms, hence odd. It exceeds 945 but would have to divide 945. Impossible.

Thus $n+1$ contains at most three factors of two and

$$\boxed{n+1\mid 945\cdot 8=7560.}$$

This is precisely the $m=4$ instance of the [odd-limit theorem](../seven/OddLimit.lean). Its weight sum is 1,689, which is odd. **nine_test** uses the proved equivalence directly.

## What the kernel checks

The complementary divisor $d=7560/(n+1)$ is between 1 and 378 because $n+1\ge20$. Of these, exactly 50 divide 7,560. The kernel checks the implication for all possible divisors. No upper bound on n was assumed.

The program **along** walks one row of Pascal's triangle from left to right. It starts with coefficient and running total both equal to one. Its next coefficient is

$$C_{j+1}=\frac{(n+1)C_j}{j+1}-C_j.$$

The division is exact by the marked-subset identity, including after the coefficients vanish. **along_exact** proves both values agree with the original recursive count. For each $d$ the proof evaluates $S(7560/d-1)$ and compares it to $2^{\lfloor\log_2 S\rfloor}$ using only integer arithmetic. Only $d=378$ passes, yielding $n=19$. [All 50 counts](counts.json) are available separately for inspection. The Lean proof computes its own values.

If we ask only for powers of two, the complete answer is $n\le 9$ or $n=19$. The first cases cannot have a tenth swap.

## Why reading farther saves one read

For this second problem the observer knows that n is one of the 50 candidates. It can request individual bits of $S(n)$, with zeros above the highest set bit. It cannot see n, the length of the representation or any other information. It needs only to decide whether the warning costs extra.

Number bits from the right starting at 1. The Lean source uses zero-based indices.

| Places inspected | Candidates matching nineteen |
| --- | --- |
| 8, 11, 15 | 19 and 27 |
| 3, 8, 11, 15 | 19 |
| 8, 11, 20 | 19 |

A raw count can be much larger than the nineteen-bit guarded message for the winning case. For example $S(27)=8,192,524$. Looking farther into the candidate count lets the observer save a read.

For **two reads anywhere**, ten losing rows below $2^{40}$ in count suffice as witnesses. Every higher position reads zero on this small set and on nineteen. For each pair of positions, the kernel exhibits a loser matching the winner on both.

For **three reads among the first nineteen**, a different set of sixteen losing rows suffices. The kernel checks all triples, including repeated positions. For any adaptive strategy, follow its path on nineteen. A matching loser returns the same first answer, so the strategy asks the same next question. It therefore follows the entire same path and gets the same verdict. That rules out every such strategy.

These lower bounds and the two successful strategies prove an exact tradeoff. Reading anywhere needs three probes. Restricting the reader to the first nineteen positions needs four. Reaching position twenty is necessary and sufficient for the three-probe minimum. The page also offers positions 12, 18 and 20, a second successful triple checked by finite enumeration. These are costs of inspecting a count. They do not change the message width.
