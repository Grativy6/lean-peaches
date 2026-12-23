# One place left for a prime

[Try the sixteen endings](index.html) · [The 40 prices](index.html#price) · [Two clocks](index.html#clocks) · [Argument](ARGUMENT.md) · [Lean and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The previous study asked about primes that divide n + 1. Looking at n itself alongside that neighbor gave a second way to read the same proposed exponent.

## At most one, over all run counts

There are n labeled runs. Each subset of at most k changed runs needs its own fixed-width name. If larger subsets exist, they all share one more name. The warning costs another bit exactly when n > k and the legal count S is a power of two.

**With 16 swaps allowed, at most one run count can hit with a prime exponent.** Here the exponent is b in S = 2ᵇ. The first hit, at 33 runs, uses b = 32.

An earlier theorem gave each later hit a different four-bit ending. The new [Lean theorem](JustOne.lean) puts every hit with b prime in **0001**. Even a later hit there with a composite exponent would use that place up.

| Exponents considered at 16 swaps | Possible last four bits of a later row | At most this many later hits |
| --- | --- | ---: |
| All exponents | All sixteen endings still under consideration | 16 |
| Prime b | 0001 | 1 |
| b = pᵃ, a positive, p prime and p ≥ 16,775,000 | 0001 or 0111 | 2 |

The last bound covers the whole family at once. For the second ending the base would have to equal 1,218,083,957 or 16,771,074,169. When the exponent is that number itself, the [two remainder tables](TwoTables.lean) rule it out. Higher powers are a separate question.

### What the two neighbors tell us

At a prime-exponent hit, **both n and (n + 1)/2 divide 2ᵇ − 1**, and their product does too. A divisor of this number has remainder 1 or 7 modulo 8 because b is odd. For the two neighbors to fit together, n has to leave 1 modulo 16. More precisely n leaves 1 modulo b and n − 33 is divisible by 2^36 exactly, with no further factor of two.

## Where the 40 prices come from

The older odd-allowance study showed that no positive constant c makes n + 1 divide cS on every late row for an even allowance. The empty choice is the reason.

At 16 swaps, subtract one. Now n + 1 always divides **1,680 × (S − 1)**. This multiplier is optimal even after dropping any finite number of rows. At 1,679 runs the smallest multiplier is only 336. The first row needing all 1,680 is **3,359**.

Across rows the smallest multiplier takes every divisor of 1,680 as its value. Each of the 40 prices occurs in every interval of 1,058,400 consecutive runs. This length is sufficient. The general [price theorem](EveryPrice.lean) covers all k, including zero. These are arithmetic prices, separate from the cost in message bits.

## Two yeses that cannot be the same yes

At 98 runs and 17 swaps, division by 3 leaves 2. Powers of two can do that with any odd exponent. Division by 11 leaves 9. Powers of two can do that with an exponent ending in 6. **Each reading permits a power of two. No common exponent works.**

Try 494 runs next. Both observations now accept an exponent ending in 0. Inspect the full integer to see why the warning fits anyway. For every odd k from 11 to 25 and n + 1 = 99t, the [joint test](NinetyNine.lean) accepts exactly 10 of the 33 residues of t.

## Unresolved

The prime-exponent place may be empty. We have not found a later hit at 16. The proof does not decide the remaining exponent families or give a final row for the general search. The all-allowance investigation continues.
