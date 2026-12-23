# Four times the LCM · A stopping rule for every odd limit from three up

[Open Claim Window](index.html) · [Human proof](ARGUMENT.md) · [Replay map](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang.

The sender must name any set of at most k changed positions among n labeled runs. All larger sets share one overflow warning. A **hit** means adding this possible warning raises the minimum fixed width by one bit.

## The shortcut

Write L for the least common multiple of 1 through k. For every odd k at least three, every hit satisfies the following rule.

| Binary spelling of k | Required at a hit | Examples |
| --- | --- | --- |
| Contains a zero | n + 1 divides L | 5, 9, 11, 13, 17, 19 |
| All ones | n + 1 divides 4L | 3, 7, 15, 31, 63, 127 |

The factor four is exact. Every all-ones allowance already needs it at the halfway hit. In fact, a multiplier c works at a fixed k for all its hits if and only if either the spelling contains a zero or 4 divides c.

For a quick bound independent of the LCM, **8(n + 1) ≤ 3 × 4^k**. The exceptional hit at k = 3, n = 23 gives equality. Thus 2k − 1 binary digits suffice to name every possible hit position at an odd allowance of at least three. Changing the bound to 2k − 2 fails at the same example.

## Try it

1. Open at 31 swaps. The old divisor was 64 times the new one. At 63 runs the legal sets exactly fill 62 bits.
2. Choose **One more two**. At 127 runs the legal count has precisely 15 trailing zeroes. Its size rules out a pure power.
3. Try 11 swaps. The ordinary LCM is already enough. At 255 swaps the improvement over the old divisor is a factor of 4,096.

The factor is an exact ratio of divisors. The cost of a search also depends on how it uses the divisors.

## Unresolved

Dividing the new bound is necessary. A surviving candidate must still have a legal count equal to a power of two. The theorem gives a finite decision for each odd allowance. A simultaneous proof of uniqueness at every odd allowance from five up is still open in this study.
