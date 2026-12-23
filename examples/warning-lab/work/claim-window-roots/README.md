# The missing pair

[Open the reader](index.html) · [Read the argument](ARGUMENT.md) · [Proof and replay map](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. The study keeps the original contract. A hit is a run count at which one shared overflow answer increases the optimal fixed width for naming subsets of at most k changed runs.

## At 46 swaps

**There are between 1 and 45 hits across all natural run counts.** [Crossing](Crossing.lean) states this with ordinary binomial coefficients and explicit finiteness. The known hit is row 93.

| Checked fact | What it gives |
| --- | --- |
| The 16-bit search finds 1,224 matching positions in a period of 2,097,152. | The positions group into 44 distinct branches. |
| There are exactly 44 distinct 2-adic roots of the degree-46 polynomial. | At most 44 hits from row 2^102,674 onward. |
| Through row 2^131,075 − 1 the only hit is 93. | The two intervals overlap. Add at most one earlier hit. |

The first number counts row positions in a period. The second counts persistent binary endings. Neither one counts actual hits.

In the [46-swap proof](index.html), open **One lift later**. The first six entries of branch 42 refer to 93. The next representative needs 136 binary digits. Its low 32 digits still give 93. Its count leaves remainder 22,795 modulo 131,071, which excludes it.

## What holds in general?

- [A successful census](CountBoth.lean) returns exactly as many branches as there are distinct 2-adic roots. Incomplete searches certify no such count.
- [A missing pair](MissingPair.lean) is the smallest possible nonzero deficit after a successful census. With all roots present, the discriminant is a square. With exactly two missing, it is a nonsquare. A square and an incomplete root set would entail at least three missing roots.
- [A sufficiently late hit](Arrival.lean) determines a binary root. From k = 16 upward the [tighter cutoff](Reassigned.lean) makes the assignment injective over the whole later interval. Thus each missing root removes one slot. A nonsquare discriminant alone removes at least two.
- [The new size rule](Thresholds.lean) guarantees at most k hits from row 2^(14 k² (⌊log₂ k⌋ + 3)) onward. The smaller exact threshold used for 46 is in [the proof](ARGUMENT.md). The multiplier is sharp for covering the displayed sufficient thresholds.
- [The capped procedure](Certified.lean) can start at any chosen precision. If the attempt fails, there is a proved fallback depth. Failure **at that depth** rules out a late hit. The worst-case computation can be very large.

## What did the survey find?

The [chart](index.html) covers allowances 2 to 2,048. The finite survey found 127 deficits of two and 1,920 full counts. There were no other deficits in that range. The test “k leaves 14 or 27 modulo 32” predicts most of the short lists and gets nine cases wrong. One of them is 590.

The 255 integer discriminants computed through 256 give exactly the same exceptions there. The eight original exceptions through 128 are also proved in Lean individually. The complete chart is an executable experiment.

## Unresolved

There may be no further hit at 46. The proof gives a ceiling. Whether every positive allowance admits a successful zero census, whether a loss greater than two occurs in this family, and the general uniqueness question from four upward remain open here.
