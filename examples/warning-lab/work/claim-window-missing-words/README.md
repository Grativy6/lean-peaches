# 44 for the wrong reason

[Open the offline reader](index.html) · [Human argument](ARGUMENT.md) · [Source and replay map](MAP.md)

## About this study

22 December 2026 · Main-room Hearthline for Chris Pang, using Room A’s checked result on binary roots and the main room’s earlier address decoder. The original question is still when one shared overflow warning increases the minimum fixed width for reporting up to k swapped positions among n labeled runs.

## The count that fooled us

With 46 swaps, ask for ten guaranteed zero bits in the legal count. Inspect seven digits of the square fit. You get exactly 44 different readings. The polynomial has exactly 44 binary roots. Did you identify all of them?

**No.** The root addresses 37 and 293 modulo 512 share label 109 in this short reading. Meanwhile a row ending in 10 modulo 128 can give label 118, which no root supplies. One merger and one extra reading cancel in the total.

Select **One per root**. Eleven known zeros and nine digits suffice. Then try **One too far**. The stronger view can distinguish finite rows before the count check can establish that all those distinctions persist.

## Exact results

Write L for digits read, d for the guaranteed number of low zeros in the count. A faithful reading gives one distinct label per root, with every observed label accounted for. The conditions below are necessary and sufficient for every lower cutoff on the rows.

| Swaps | Roots | Faithful exactly when | Correct total but wrong match |
| ---: | ---: | --- | --- |
| 14 | 12 | d ≥ 12 and 5 ≤ L ≤ d − 1 | L = 4 and 3 ≤ d ≤ 11 |
| 46 | 44 | d ≥ 11 and 9 ≤ L ≤ max(9, d − 3) | L = 6 and d = 5, or L = 7 and d = 9 or 10 |

Across all choices of width and depth these are the only 12 deceptive settings. The special case of six digits and five zeros merges away three labels while admitting three others. The remaining 11 cases exchange one for one.

## What survives at an actual hit?

At 46, each potential hit after row 93 has a unique nine-digit reading among all such later hits. The same reading is available from the exponent of its legal count. The earlier upper bound of 45 hits is unchanged. We now have a way to label those possibilities.

1. Read the nine low digits above the fit’s fixed ending. The known hit at 93 gives 101 in decimal.
2. When the reading differs from 101, keep the branch label.
3. When it equals 101, ask for digit 91, numbering from the low end. One means row 93. Zero keeps the branch label. The other 81 digits need not be read.

[The code](SixBits.lean) reserves zero for row 93 and numbers the other 44 labels from one through 44. Six bits are sufficient to identify every actual hit. Six are necessary for preserving this larger catalogue, which also serves all ordinary rows passing the specified deep divisibility check. We have no lower bound of six bits for actual hits alone.

**Try Ask one more bit.** Adding 2⁹⁰ to 93 gives an ordinary row with the same first 90 reading digits. Its legal count has 94 zero bits at the bottom and 3,949 binary digits in total. It is a false alarm. An even stronger finite check always admits some matching 90-digit reading beyond any requested cutoff, with the witness allowed to change.

## Unresolved

No second 46-swap hit is established. The root count is an upper bound on distinguishable later hits, not a count of observed additional hits. The general uniqueness problem remains open. The 14-swap result about possible readings lives alongside the earlier proof that only 29 is a genuine hit there.
