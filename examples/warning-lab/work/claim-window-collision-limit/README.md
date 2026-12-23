# Seven questions

[Open the reader](index.html) · [Two-minute explanation](RETURN.md) · [Reasoning](ARGUMENT.md) · [Proof and replay map](MAP.md)

## About this study

22 December 2026 · Christopher D. Pang with Hearthline. A connection between Workshops 47 and 48 and the 16-swap study.

[The Same Draw](../../../same-draw/index.html) · [Can You Break It?](../../../can-you-break-it/index.html) · [Eight-page workbook](../../../can-you-break-it/Can-You-Break-It.pdf)

The threshold stays still. You can ask, for any draw 0 through 99, whether the draw is below it. A means yes. The true threshold can be anything from 0 through 100 inclusive.

1. Start at 60. Finish the search in seven rounds. Keep just the two highlighted draws and their replies. They give a complete check of 60.
2. Choose six rounds. Seven individual tests now fall five possible answers short, even if you vary the budget after every reply.
3. In the second notebook, ask 42 twice. Then try the slowest route. Compare attempts, genuine gains and remaining rivals.
4. Open the real-row example. Any finite tie length occurs on ordinary rows that never earn the extra bit. The construction works arbitrarily far out.
5. Switch to **Two readings**. At exponent 72,761 there are two possible row endings, then two, then one, then none. Try 91. A common factor of 17 alone would have predicted a tie. Even the first digit fails.

## The warning-bit result

Fix 16 allowed swaps among n labeled runs. Count every subset of size at most 16, using a fixed-width code and one additional warning shared by all larger subsets. For n > 16 the warning costs its own bit exactly at a power of two. Row 33 is the known answer.

For any proposed exponent b, the two integer readings determine a single candidate for a different row. A finite divisibility check decides whether the candidate is real. At base 17 the number of tied digits is exact. At base 29 the two readings never confuse distinct endings of the same length.

The 101 test thresholds can all be realized as last ties of genuine row readings. This transfers the costs of finding an unknown threshold to an observer who only gets tie or no-tie replies. The illustrated rows deliberately fail the power-of-two test. No assumption about the distribution of special exponent targets is needed.

## The records

The larger 4.37.0-rc1 proof export covers 168 named results and the smaller covers 77. Forty are shared, for 205 distinct names. Both export readers accepted both records. The original two studies also replayed on their pinned Lean 4.24.0. Browser observations and the Python survey are finite checks.

## Unresolved

The test decides one exponent at a time. It leaves open whether any exponent supplies a second row at allowance 16. The all-allowance classification is also open.
