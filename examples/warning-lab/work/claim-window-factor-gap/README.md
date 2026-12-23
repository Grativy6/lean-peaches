# Beyond every fixed multiple

[Two clocks](index.html) · [Quadratic gap](index.html#gap) · [Read the argument](ARGUMENT.md) · [Proof map and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. This chapter takes the earlier gap after halfway and asks whether its slope has to stay fixed.

## One warning

There are n labeled runs. Up to k can change. A fixed-width message must name the changed subset exactly. If more changes are possible, reserve a single additional answer for all of them. A **hit** is a row where that extra answer increases the minimum width by one bit.

The number of legal messages is Sₖ(n) = Σ choose(n,j) for j from 0 through k. A hit occurs exactly when n > k and Sₖ(n) is a power of two. At n = 2k + 1, every subset pairs with its complement and exactly one of the two is legal. The count is 2^(2k). This is the first hit.

## What Lean proved

For **every positive k**, a later hit must satisfy **both**

$$n>3(k+1),\qquad n>\frac{k^2}{2^{46}}.$$

If n has at least 512 binary digits, **or** k is at least 2²⁷⁹, every later hit must also satisfy

$$n>\frac{k^2}{256}.$$

This works for odd and even allowances. Fix any positive multiplier t. Once k ≥ 2⁴⁶ t, the only hit through tk, if halfway lies in that interval, is halfway itself. The result gives a lower bound on the location of a second hit. It does not guarantee a second hit or give a last row to search.

The constants matter. At ordinary small limits the earlier linear guarantee is stronger. The interface compares the actual ranges.

| Allowance | Continuous coverage starting at zero | Another covered interval |
| --- | --- | --- |
| 16 | Through 51 from these bounds | — |
| 2⁴⁸ | Through 2⁵⁰ | — |
| 2²⁶⁰ | Through 2⁴⁷⁴ | 2⁵¹¹ through 2⁵¹² |
| 2²⁷⁹ | Through 2⁵⁵⁰ | The ranges meet |

At k = 2²⁷⁹ the only hit in this entire interval is 2²⁸⁰ + 1. The [formal result](QuadraticGap.lean) includes the ordinary binomial-sum statement with the saturated rows restored. [OneDissent](OneDissent.lean) gives a stronger way to reject a proposed exponent in the quadratic region. A single prime dividing the outside coefficient must disagree.

## A small example you can play

At 16 swaps, start with the last 17 binary digits. Compare 33 runs and 2,097,185 runs. The readings agree now and **at every future step** if we advance both by one at a time. The first row wins. The second would require an exponent that is even modulo one clock and odd modulo the other. That is impossible.

Try 42 bits. Row 351,843,720,888,353 now plays the same role.

For every binary ending, among any 323 consecutive extensions in that class, the clocks at 17 and 19 reject **160** and leave **163** compatible. Their agreement is only a necessary test. Row 36 passes both and loses. Even with the entire future binary trace of fixed positive width supplied, keeping the future of this two-clock test costs exactly **nine additional bits**.

## Why 29 came up again

The divisor estimate uses the smallest integer c for which τ(m)⁵ ≤ c⁵ m holds at every positive integer m, where τ counts positive divisors. The answer is 29. The integer 6,064,949,221,531,200 has 40,320 divisors and defeats 28. In a different estimate, L²⁰ / 2ᴸ has its unique maximum at L = 29. [Both checks](TwoTwentyNines.lean) are exact. These local optima do not imply that the final gap constants are sharp.

## Unresolved

The general classification above the covered ranges is open. In particular, this proof leaves open whether the 16-swap case has a hit beyond 33. Earlier work already excluded much longer finite intervals at that particular allowance. The result here is uniform in the allowance.
