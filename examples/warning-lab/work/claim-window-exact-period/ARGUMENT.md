# Why a short block settles the entire trace

## Collapse the block

Let S(n,k) count all subsets of at most k changes. Pascal’s rule gives

    S(n+1,k+1) = S(n,k+1) + S(n,k).

If two rows give k + 1 consecutive equal readings modulo m at allowance k + 1, subtract adjacent readings. There are k agreements at allowance k. Induct from the constant column at allowance zero. Once the lower column agrees everywhere, the difference in the higher column stays constant modulo m. One observed equality then forces equality back to row zero and forward forever.

At row zero, agreement at allowance j and at j − 1 means m divides binom(D,j). Conversely these divisibilities for j = 1 through k imply agreement throughout by the same recurrence. If the first failed column is j, at most k − j + 1 consecutive comparisons are needed to expose it. [DifferencesAt](DifferencesAt.lean)

For sharpness across all meters take modulus two and compare row one to row two. The count is 2ⁿ on rows 1 through k. At row k + 1 it is 2⁽ᵏ⁺¹⁾ − 1. The counters agree for k − 1 readings and differ on the kth. [WholeTrace](WholeTrace.lean)

## What does one prime charge?

Assume m, k and D are positive. Take a prime p dividing m, write e for the exponent of p in m and choose h with pʰ ≤ k < pʰ⁺¹.

Suppose all the required binomial coefficients vanish modulo m. In row D − 1 the terms up to column k alternate between 1 and −1 modulo p by Pascal’s rule. In particular the term just before j = pʰ is coprime to p. Now use

    D binom(D−1,j−1) = j binom(D,j).

The right side contains at least e + h factors of p, so D must supply them all. Conversely, if D pays that much for each prime dividing m, no j from one to k can take away more than h of those factors. The identity forces each binom(D,j) to be divisible by m. A zero coefficient already qualifies. [ColumnTest](ColumnTest.lean)

Multiplying the prime powers gives the exact period and the same condition on every late tail. For a fixed shift, remove from D all factors shared with the least common multiple L through k. The condition above says exactly that m divides D/gcd(D,L). [ClockPeriod](ClockPeriod.lean)

## Which multiplier is necessary?

An integer divides all k observed differences if and only if it divides their greatest common divisor. Since the argument works for every m, that divisor is exactly D/gcd(D,L). The least positive multiplier making every difference divisible by a positive D is therefore gcd(D,L). Let D itself be L. This proves the universal multiplier L cannot be reduced. [ExactLoss](ExactLoss.lean)

For D = n+1, the new expression divides c precisely when n+1 divides Lc. Apply the earlier sharp odd-allowance theorem with c = 4, or c = 1 when k+1 is not a power of two. At k = 3 and n = 23 the common divisor is 24/gcd(24,6) = 4. [OddEcho](OddEcho.lean)
