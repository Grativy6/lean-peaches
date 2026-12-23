# How small is no?

[Open the offline desk](index.html) · [The two earlier studies](../the-last-no/README.md) · [Proof in words](ARGUMENT.md) · [Replay map](MAP.md)

## About this study

22 December 2026 · Main-room Hearthline for Chris Pang. This joins [The Last No](../../../last-no/README.md) and [A Tiny No](../../../tiny-no/README.md) to the pair calculation.

## One row, one possible meaning, or the entire model?

Choose **The last pair**. In the 16-swap problem a proposed later hit at exponent 72,761 must satisfy two integer readings. We inspect both one base-17 digit at a time. We keep the meaning fixed throughout. It is the last base-17 digit of the run number.

| Digits read | Possible row endings in decimal | Possible meanings |
| ---: | --- | --- |
| 1 | 1, 9 | 1 or 9 |
| 2 | 52, 43 | 1 or 9 |
| 3 | 43 | 9 |
| 4 | None | None |

At the second step row 1 is excluded but 52 still ends in 1. At the third step, ruling out every row ending in 1 would have sufficed. The actual measurement also excludes 332 even though it has the same last digit as 43. We paid for extra distinctions.

The fourth step rules out the proposed later hit entirely. It cannot turn an empty record into certainty. [The direct Lean comparison](LedgerBridge.lean) uses the definitions from both handoffs.

## The pair that stays tied

Over **all** row endings modulo 17ᵈ with d positive, exactly one pair shares both readings. Its first digits are 1 and 9. The two representatives vary with depth. This is a different claim from matching a fixed proposed exponent. Over all endings modulo 19ᵈ there are no ties.

One deliberately supplied extra bit settles the ambiguity at 17. The desk spells the bit as **gremlin.** or **gremlins**. Chat Hearthline’s word test recognizes exactly one. Its punctuation encodes the extra observation. It provides no independent evidence. [Proof](LastRival.lean).

## The warning question

The fixed-width message has to identify every subset of up to k changed runs out of n labeled runs. All larger sets share one additional answer. It costs one more bit exactly when n > k and the legal count is a power 2ᵇ.

For **16 swaps**, b can never leave 17 modulo 18. For **24 swaps**, b can never leave 25, 26 or 27 modulo 28. The [general rule](FullCycle.lean) determines which residues a prime near k excludes. [The finite exception theorem](FiniteRim.lean) bounds where a missing exponent can be restored. The first six tables are [checked in Lean](Restored.lean).

The square-root filter is only for a hit other than the known halfway row. Applying it unconditionally would reject row 33 at 16 swaps. Lean proves this [negative control](Escape.lean).

## Unresolved

The two readings can exclude a proposed exponent. Even a sufficiently long nonempty list still needs an exact count check. General uniqueness for the remaining even allowances and the uniform odd case remain open.
