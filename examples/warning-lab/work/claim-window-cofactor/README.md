# The second question

[Try two bits](index.html) · [Find the smaller row](index.html#descent) · [The gap](index.html#gap) · [Check a period](index.html#checks) · [Seventeen again](index.html#seventeen) · [Argument](ARGUMENT.md) · [Lean map](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The last study handled prime-power exponents. This chapter lets the exponent contain another factor and asks what the reader can infer before seeing a full row.

## The rule

There are n labeled runs. Every subset of up to k changes gets its own name in a fixed-width report. If larger subsets exist, give them one shared warning. A **hit** means that adding that answer increases the width by one bit. This happens exactly when n > k and the number of legal messages is a power of two,

$$ S_k(n)=\sum_{j=0}^k\binom nj=2^b. $$

Write the exponent as **b = a × pᵉ**, where p is a prime and e is positive. We call a the multiplier.

## 1. Can we ask the second question after hearing the first answer?

At sixteen swaps, across **all** exponents of the forms pᵉ, 2pᵉ and 3pᵉ combined, Lean proves that there are at most four hits after row 33. There is no size restriction on the prime. The only possible later records are below. Positions are counted from the right starting at 1.

| Multiplier | Low four bits of n | First answer | Where to look next | Reply |
| ---: | --- | --- | --- | --- |
| 1 | 0001 | 1 | Bit 2 | 10 |
| 2 | 0010 | 0 | Bit 4 | 00 |
| 3 | 0011 | 1 | Bit 2 | 11 |
| 2 | 1010 | 0 | Bit 4 | 01 |

**The same two-bit budget has two different reach requirements.**

* Choose the second position after seeing bit 1. The first four bits suffice.
* Fix both positions beforehand. No pair among the first ten works. Bits **1 and 11** are the only working pair among the first eleven.

The earlier proofs determine the first 37 bits of a possible hit from its four-bit ending. That makes the comparison possible. The candidate records are necessary readings. Their occupancy is unknown.

The already proved hit at row 33 shares 36 bits with the first possible rival. Bits 1, 11 and 37 separate all five records. For the three families above, the adaptive pair and “Does 3 divide n?” also suffice under the promise of a hit. Row 33 itself allows two labels for b = 32, namely 2⁵ and 2 × 2⁴. On every later hit the multiplier is uniquely determined by n modulo 4.

## 2. A smaller row is sometimes compulsory

Fix any positive k and a. Apart from an explicit finite set of primes, an exact count of 2^(a × pᵉ) forces a **smaller** row whose exact count is 2^a. The smaller row either allows all subsets, or is itself a paid warning.

Try k = 1. The 32,767-run hit has exponent 15 = 3 × 5. At seven runs the count is exactly 8. Try k = 2 next. The numbers 29 and 8 agree modulo 3, but the true counts skip from 7 to 11. That prime allows a false lead.

The [general theorem](Descent.lean) gives an exact finite test and identifies its exceptions. For even allowances the two neighboring numbers n and n + 1 give a [shorter comparison](Adjacent.lean). At k = 16 this yields possible endings for every multiplier from 1 through 16 beyond a stated sufficient bound on p. The run count leaves remainder a modulo 120. At a = 32 the smaller row must be 33.

## 3. Seventeen brings two more primes

At k = 16, if **17 divides b**, then

$$ 17\mid b\quad\Rightarrow\quad68\mid b\quad\Rightarrow\quad204\mid b\quad\Rightarrow\quad612\mid b\quad\Rightarrow\quad1836\mid b\quad\Rightarrow\quad3672\mid b\quad\Rightarrow\quad14688\mid b. $$

Since 14,688 = 17 × 32 × 27, no exponent 17 × pᵉ can work, even at e = 0. This is an unrestricted result. It applies at every run count. The number 14,688 itself passes the six local tests, yet the earlier size bound independently rules it out. [Try the steps](index.html#seventeen).

## Unresolved

Row 33 remains the only known hit at sixteen swaps. We have bounded some families and excluded others. No new hit or general last row follows from this chapter. The all-allowance classification remains open.
