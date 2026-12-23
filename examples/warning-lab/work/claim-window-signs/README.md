# The same four bits

[One question](index.html) · [Switch off lamps](index.html#lamps) · [Try the 17 certificates](index.html#proofs) · [Argument](ARGUMENT.md) · [Lean and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The previous prime-power theorem needed a prime base at least 16,775,000 and left two possible later endings. This chapter removes that cutoff and rules out the second ending.

## The result

There are n labeled runs. Every subset of at most 16 changes needs its own fixed-width message. All larger subsets, if any, share one warning. A **hit** occurs when the warning costs an extra bit. Equivalently n > 16 and the number of legal messages S is a power of two.

Consider every hit with

$$ S = 2^b,\qquad b=p^a,\qquad p\text{ prime},\quad a\ge1. $$

**At most one such hit can occur after 33 runs.** This covers all run counts and all prime bases at once. It includes a prime exponent by taking a = 1.

| What the reader sees | Known hit | Any later hit in this family |
| --- | ---: | ---: |
| Number of runs | 33 | Unknown |
| Last four bits of n | 0001 | 0001 |
| Remainder of n modulo 6,435 | 33 | 1 |
| Does 3 divide n? | Yes | No |

The first hit has 2³² legal messages and 32 = 2⁵. The four-bit theorem in the earlier study guarantees that **later** hits cannot share the same four-bit ending. It allows one to share an ending with 33.

Under the promise that the row is a hit in this family, one bit suffices to identify it among the possibilities. Zero bits suffice exactly if 33 is the sole hit. [OneEnding](OneEnding.lean) proves both directions.

## How to fool the reader

Choose p = 23 in [the first experiment](index.html). The number 1,404,832,262,914,081 has the right ending, leaves remainder 1 modulo 205,920 × 23 and has exactly 36 factors of two in n − 33. It passes all ten lamps too. Its exact legal count has **375 ones** in binary. A power of two has one. This is a direct calculation for a deliberately constructed row. The example makes no claim to pass the other bounds.

## How the proof found the ending

1. At odd exponents, ten nearby numbers give the same ten yes-or-no answers when read from the low four bits and from n modulo 6,435. The two readers see very different parts of n.
2. For prime bases above 16, the nearby numbers and two divisor constraints leave seven shapes. Five small prime-base checks and one missing remainder remove every alternative to the first.
3. For bases 2, 3, 5, 7, 11 and 13, a collection of missing remainders handles all sufficiently large powers. The earlier size theorem handles the rest.
4. In the remaining shape the only possible later ending is 0001. The earlier uniqueness theorem finishes the count.

The calculation uses 17 distinct polynomial certificates for 20 exponent classes. Three checks are reused. The proof works over all n. The [integer survey](survey.py) also checked 628,890 individual rows across 12 moduli.

## Another observation hiding inside the lamps

The sixteen endings give fifteen distinct words. Endings 0111 and 1111 agree at every lamp. Five fixed lamps can preserve all fifteen words. Four cannot. With the remainder modulo 6,435 known, one additional bit resolves the only tie. These are exact statements about the observation table. A row that passes the table can still fail the full count.

## Unresolved

We have not found a later hit. It remains open whether there is one even in this family. Exponents with two or more distinct prime factors require further work. The full warning-bit classification stays open.
