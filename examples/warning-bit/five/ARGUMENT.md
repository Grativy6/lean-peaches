# Why the sixth change costs a bit only at eleven

[Guide](../README.md) · [Main proof](FiveSwaps.lean) · [Bit readers](FiveReads.lean)

## The price of one more answer

Let $S(n)=\sum_{j=0}^5\binom nj$ count all subsets of at most five changed runs, including no changes. A fixed-width report with $b$ bits can distinguish $2^b$ answers. A warning raises the minimum width exactly when a sixth change is possible and $S(n)$ is a power of two. This is the earlier theorem `power_iff`.

For $n\le5$ every subset is legal and no warning is needed. For $6\le n\le10$ the allowed family contains strictly more than half of all subsets, by complementing each omitted subset, yet omits the full set. Its size is strictly between consecutive powers of two. At $n=11$ exactly one member of every complementary pair is legal, so $S(11)=2^{10}$. This proves existence. Uniqueness is the interesting part.

## Pair the terms

Write $C_j=\binom nj$. Choosing a group of $j+1$ from $n+1$ positions and marking one member gives

$$
(j+1)(C_j+C_{j+1})=(n+1)C_j.
$$

The left side first picks the group, splitting on whether the last position is in it. The right side picks the marked member first. Use this identity at $j=0,2,4$, with denominators 1, 3 and 5. Clearing them gives

$$
15S(n)=(n+1)R,\qquad R=15+5C_2+3C_4.
$$

Assume $n\ge11$ and $S(n)=2^b$. Both factors on the right divide $15\cdot2^b$. In particular, every odd divisor of either factor divides 15.

## Why n + 1 divides 60

Suppose $8\mid n+1$. Apply the marked-group identity at $j=0,1,2,3$. The multiplier $j+1$ supplies at most two factors of two, so each adjacent sum must be even. Starting from $C_0=1$, the first five entries must all be odd.

Then $R$ is a sum of three odd terms. This makes it an odd divisor of $15\cdot2^b$ that exceeds 15, which is impossible. So $8\nmid n+1$. The odd part of $n+1$ divides 15 and its power of two divides 4. Therefore

$$
n+1\mid 4\cdot15 = 60.
$$

There is no upper bound assumed on $n$ or $b$. The divisors of 60 that are at least 12 yield exactly five rows.

| Runs | Legal answers | Low five bits | Power of two? |
| ---: | ---: | :---: | :--- |
| 11 | 1,024 | 00000 | Yes |
| 14 | 3,473 | 10001 | No |
| 19 | 16,664 | 11000 | No |
| 29 | 146,596 | 00100 | No |
| 59 | 5,495,792 | 10000 | No |

Lean derives these numbers from the original count via $120S(n)=(n+1)[120+n(n-1)(20+(n-2)(n-3))]$ for $n\ge3$. The finite case split follows the divisibility proof. A power of two this large has five trailing zeros, and only the first row has them. This completes both directions of `five_iff`. The unguarded sum itself is a power of two exactly for $n\le5$ or $n=11$.

## How much of that last column do we need?

Suppose a reader knows only that the row is in this table and can inspect fixed binary positions of the count. Two positions suffice. The place worth 4 separates 29 from 11. The place worth 16 separates the other three alternatives from 11. Within the low five places, 29 and 59 force both choices.

Even if we let the reader choose a single place anywhere, at least one alternative matches eleven there. For the lowest twelve places the proof checks against 14, 19 and 29. At every higher place 11 and 14 both show zero. Any function of the resulting single bit must give the same answer on that collision.

This is a statement about inspecting raw positions in a count. If a sender already knows the verdict it can send that Boolean in one bit. If the reader already knows n it can compare n with eleven directly. The guarded report naming actual changes is a separate task.
