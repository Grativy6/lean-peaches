# One takes six

[Try the reader](index.html) · [Remove a test](index.html#tests) · [See the 17 steps](index.html#lifts) · [Choose a multiplier](index.html#primes) · [Argument](ARGUMENT.md) · [Lean and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Before One](../../../before-one/README.md) asked when a sequence of observations earns the number one. Here a different question about one emerges from the sixteen-swap problem.

## Could the next warning be hiding just beyond the graph?

Give each subset of at most 16 of the \(n\) labeled runs a separate fixed-width name. If larger subsets exist, all of them share one warning. The warning costs a bit exactly when \(n>16\) and

$$ S(n)=\sum_{j=0}^{16}\binom{n}{j}=2^b. $$

At **33 runs**, this gives \(2^{32}\) ordinary names. The warning raises the width to 33. Lean now proves that this is the **only hit** for every \(n\) whose ordinary binary representation needs fewer than

    4,357,523,451,857,029,822,783,363,058,457,018,972,303 bits.

The threshold counts the bits needed to write the run count itself. It says nothing about the length of a formula describing that count. An unbounded proof of uniqueness is still open.

## The eighteen labels

Let \(M=\operatorname{lcm}(1,\ldots,100)\). For every exact count \(S(n)=2^b\), the residue of \(b\) modulo \(M\) must be one of

    0  1  2  3  4  5  6  7  8  9  10  11  12  13  14  15  16  32

All eighteen occur. Rows 0 through 16 give the first seventeen and cannot overflow. Row 33 gives the last. Every later hit would have to wrap around the period at least once.

The [seventeen steps](index.html#lifts) start with the corresponding theorem for the LCM through 32. They check 641,043 rows across 171 additional prime tables. Each step initially rules out every new position. With the benefit of the later steps, **170 of these 171 tables are enough and necessary**. Keep all the others and either 739 or 821. Drop both and five extra remainders survive. Two of those lead back to the same old label, zero.

## Where one earns its name

After the prime screen, allow just one kind of question about the exponent. Does a chosen number divide it?

| Task | Exact cost | Reason |
| --- | ---: | --- |
| Give the 18 labels arbitrary binary names | 5 bits | \(16<18\le32\) |
| Choose each divisor after seeing previous answers | 6 in the worst case | Each prime through 13 has to be checked along the branch for 1 |
| Commit to the whole list first | 11 | Every prime power in the labels needs its own test |

Try **What if we feed it 17?** It answers no to 2, 3, 5, 7, 11 and 13. So does 1. The proof of the reader depends on a prior restriction. Leave that restriction behind and the same six answers can confidently point to the wrong label.

Even if you only use very large rows and exponents, both question prices remain sharp for passing records. Such records can be wrong about the original equality. We have a theorem about the information they carry.

## If 17 divides the exponent

Write \(b=17t\) with \(t>0\). Then \(t\) must be a multiple of \(M/17\), which has 24 distinct prime factors. The [same test](index.html#primes) works for every multiplier from 17 through 100 except 32. The exception already has a witness at 33 runs.

## Unresolved

We do not know whether another run count actually hits at sixteen swaps. The 170-table price applies to a particular collection and an inherited restriction. The six and eleven prices apply to a particular question language and the records passing the screen. None of these minima is a limit on arbitrary measurements.
