# The first step out

[Try the experiment](index.html) · [Mathematical argument](ARGUMENT.md) · [Proof map and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. Keep the identity of each labeled run. Work uses a fixed number of bits per report.

## Try seventeen

Suppose a program checks n labeled runs. You need a distinct report for every set of up to 17 changed runs. Add one more report for “more than 17 changed.” When does this last message force another bit?

The first time is 35 runs. Consider a possible later answer. An earlier result puts n + 1 among the divisors of 12,252,240. Can we throw out every divisor that contains the full factor of 16?

Write n + 1 = 16x with x odd. Then x is at most **765,765**. The count of possible sets needs at least 34 trailing zero bits to be a winning power of two. Try requiring just 24, then 25.

| Zeros required | Smallest compatible x | Fits the size limit? |
| ---: | ---: | --- |
| 24 | 161,793 | Yes |
| 25 | 1,210,369 | No |

The next bit of x **must** be 1. It adds 1,048,576. No choice of the remaining bits can fit under the ceiling. This entire group of rows disappears nine bits before the full test.

Open **Last fit**, advance one step and choose **Check both counts**. The page recalculates both options locally. The earlier position meets the size condition and the indicated precision. A separate divisibility test can reject it sooner.

## What Lean established

Let L be the least common multiple of 1 through k. A hit is a row where the warning increases the minimum width. The halfway hit is n = 2k + 1. Later means strictly beyond it.

* For **every odd k ≥ 5**, outside the list where n + 1 divides L/2, there are at most two later hits. One has a computable address described here. The only other possibility is the earlier exceptional candidate beyond L.
* For **odd 5 ≤ k < 524,287**, at most one later hit can lie outside that smaller list. The new procedure finds the one row that would have to be checked.
* For **odd 5 ≤ k ≤ 1,023**, every later hit has **n + 1 dividing L/2**. There is no upper limit on n in this theorem. It covers 510 allowances. The proof uses the earlier results for 5 and 7, a separate calculation for 11, and 507 individually checked stopping points.

These claims are about divisibility. Halving the LCM removes one possible exponent of two from the divisor list. It need not remove half the entries.

## The unusual eleven

The ordinary size ceiling matters. At 11 swaps, relaxing it by a factor of two admits rows 32,535 and 32,791 alongside row 23. All three have at least 22 trailing zeros in their counts. The two large counts each contain other nonzero bits. Only 23 wins.

Try 23 swaps next. One of the comparison rules that failed at 11 reverses, and **step 23** is the first exit from the surviving class.

## Unresolved

The remaining divisors can have fewer powers of two. This chapter leaves their complete classification open. Beyond the checked range the procedure still gives at most one ordinary candidate at the full power of two. Its final count must be checked whenever it survives.
