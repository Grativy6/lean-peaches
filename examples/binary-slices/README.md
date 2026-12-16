# Where did 17 come from?

[Proof map and replay](MAP.md) · [The three designs](Twice.lean) · [The prime test](PrimeBlind.lean) · [Seventeen](Seventeen.lean)

You receive the complete set of **prime numbers** that can be made by adding some of five weights. Each weight can be used once. You know the total is 33, the weights are positive whole numbers, and every different selection makes a different sum.

The report contains 17. **Was 17 itself one of the weights?**

| Design | Weights | Missing totals from 0 through 33 | How to make 17 |
|---|---|---|---|
| A | 2, 3, 4, 8, 16 | 1 and 32 | 2 + 3 + 4 + 8 |
| B | 1, 2, 4, 9, 17 | 8 and 25 | 17 alone |
| C | 1, 2, 4, 8, 18 | 16 and 17 | Impossible |

**A and B have the same complete prime report.** The ways of making 17 shown above are unique. [Lean checks both statements](Seventeen.lean). An observer who kept only the prime readings cannot settle the question.

## Why these three designs?

Start with $n\ge3$ positive integer weights and insist on distinct sums for all $2^n$ subsets, including the empty one. Write $T$ for their total. The smallest possible total is $2^n-1$. The unique optimal sizes, up to order, are $1,2,4,8,\ldots$.

Give the design **two more units**. At $T=2^n+1$ the following list exhausts the possibilities. Set $m=2^{n-2}$, so $T=4m+1$.

| Change to the binary weights | Two missing sums | Does each weight exceed the sum of all smaller weights? |
|---|---|---|
| A · Add one to each of the first two | $1,\ 4m$ | No |
| B · Add one to each of the last two | $m,\ 3m+1$ | Yes |
| C · Add two to the last one | $2m,\ 2m+1$ | Yes |

The holes come in mirror pairs because the complement of a subset with sum $x$ has sum $T-x$. There are two more grid points than subsets. We can see where both holes have to go.

- **If the ordering fails**, every weight is at least 2. The holes must be 1 and $T-1$.
- **Otherwise**, remove the largest weight. The other weights have $2m$ distinct sums, so they total at least $2m-1$. Their total is at most $2m$ because the removed weight is strictly larger. If the total is $2m-1$, the reading $2m$ falls between the two groups. If it is $2m$, the midpoint $m$ is impossible because it would agree with its own complementary sum.

[The classification](ThreeShapes.lean) proves this for the sets of attainable sums. [The weight theorem](Twice.lean) recovers the weights. All three possibilities occur and give [different complete records](SixSteps.lean).

## What the prime filter costs

Keep the slice count, total and set of prime-valued sums. The sender knows which design was used. How many fixed-width bits must accompany the record so the receiver can always identify that design?

| Visits | Missing pairs for A, B, C | Extra bits |
|---:|---|---:|
| 3 | (1, 8)　(2, 7)　(4, 5) | 0 |
| 4 | (1, 16)　(4, 13)　(8, 9) | 1 |
| 5 | (1, 32)　(8, 25)　(16, 17) | 1 |
| 6 | (1, 64)　(16, 49)　(32, 33) | 2 |

From four visits onward, [the prime report alone always leaves an ambiguity](PrimeBlind.lean). The only possible prime clues are $3m+1$ and $2m+1$. At least one is composite. The powers of two modulo 15 cycle through 1, 2, 4 and 8. Depending on the residue, one of the two candidates has a proper divisor 3 or 5.

- If a prime clue survives, one bit saying whether the design is A completes the record.
- If neither survives, all three reports are the same. Two bits are necessary and sufficient.
- At every positive multiple of six visits, [all three are indistinguishable](SixSteps.lean). Here $m\equiv16\bmod 21$, so 7 divides $3m+1$ and 3 divides $2m+1$.

[PrimeTicket](PrimeTicket.lean) uses the [PEACHES receipt decoder](../../CleanPeaches/Translation/Receipts.lean). [FirstPrices](FirstPrices.lean) checks the small counts and the infinite family. In the Lean identifiers the parameter is the number of visits **minus two**. Primality is taken in the declared integer unit. Rescaling a physical measurement can change that question.

## The complete record can survive a loss

[Recovery from unlabelled sums](Spectrum.lean) works for nonnegative real weights whenever distinct subsets are separated by a positive distance. If the two sets of weights differed, consider the smallest unmatched weight. The other experiment would have to make that reading with smaller pieces. The first experiment has all those pieces too, giving a second way to make the same sum.

With the total supplied separately, even **one erased reading** is recoverable. [Reflect all surviving readings about the midpoint](OneLoss.lean). Every reading has a different complement when there is at least one weight and all sums are distinct.

Two erasures can hide the ordering itself. On weights 1, 2, 6 erase 1 and 8. On 2, 3, 4 erase 4 and 5. Both leave exactly **0, 2, 3, 6, 7, 9**. [The general counterexample](MissingPair.lean) works for every length from three onward. If the total was never kept, one erasure can already leave two explanations. For instance, erase 4 on 1, 2, 4 and erase 8 on 1, 2, 5.

Separation is essential. The sets of weights 1, 2, 3, 6 and 1, 2, 4, 5 both produce all the integers from zero through twelve. Some selections give the same sum. A reader keeping only distinct values loses that information.

## If the weights need not be integers

Let the minimum separation be $d>0$. With disjoint slices the scalar is a subset sum. At total below $(2^n+1)d$, every weight must exceed all smaller weights combined by at least $d$. At that boundary, even over the reals, the only way to fail is $d$ times the sequence $2,3,4,8,16,\ldots$, up to reordering.

[The first argument](Unique.lean) packs the interior readings and recovers the weights from them. [A second argument](Boundary.lean) goes farther. While the excess above the boundary stays below two more spacings, a failure keeps the entire relative order of the exceptional subset sums. Each reading has moved upward by between zero and that excess. This stability result does not restrict the real weights to the three integer designs.

There is a further restriction on an integer grid. Fix positive integer spacing $u$, at least three visits, and total $(2^n+1)u+e$ with $0\le e<2u$. A failure of the ordering rule is possible [exactly when](Third.lean) $e=0$ or $e\ge 2^{n-2}$. For three visits at unit spacing, nine cells allow a failure and ten do not. The specified total must all be used.

## Where the circle enters

The [logarithmic-circle example in the OpenAI manuscript](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L7692-L7700) motivated a separate workshop problem. For each visit we fix a mask on the circle. A binary history selects some masks. The reading is the mass of their union, so a shared piece contributes once. The ordinary peak tells us if the selection was empty. No latest bit is assumed.

In this model [the overlap bound](Coverage.lean) shows that maximal spacing requires disjoint masks up to zero mass. [The equality proof](Equality.lean) then forces the binary sizes. The positions of the pieces on the circle remain free. The binary history, inverse question, integer grid and prime report are workshop choices. These results concern that declared model.

## Unresolved

If the reader can ask for only a few specific readings, which questions separate the designs cheaply when some answers may be lost? The results above cover a complete prime filter or a bounded number of losses from the full record.
