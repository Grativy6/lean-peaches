# How the two readings arise

[Play](index.html) · [Results](README.md) · [Source map](MAP.md)

## 1. The question

For a fixed positive k let S(n) = Σ choose(n, j) over j from 0 through k. For precision b define C(b) as the number of n in [0, 2^(⌊log₂ k⌋ + b)) with S(n) divisible by 2^b. At b = 0 every position in that block qualifies. At positive precision the block is one period. We also count matches for other low readings y.

A set of addresses i at which S(i) has many zero bits often lets us describe the entire count. Here we have only k − 2 such addresses. Simply ignoring the two missing entries would predict the wrong time to stop.

## 2. Study the missing pair together

Write v for the exponent of two in a nonzero integer. Clear the denominators in S with k!, whose exponent is w. The result F is monic of degree k. Let P(X) be the product of (X − i) over the chosen addresses. Suppose S(i) vanishes through B low bits at every address. Let V bound the sums of v(i − j) over j distinct from i. The earlier interpolation identity gives

    F = P Q + 2^E R,    E = B + w − V,    degree Q ≤ 2.

These polynomial identities live over the 2-adic integers. The displayed factor 2^E records how much precision the interpolation consumed. The six certificates use B = 2k + 4.

To verify a proposed quadratic q(x) = x² + ux + v₀, check F(x) − P(x) q(x) at 0, 1 and 2. At each point allow for the power of two dividing P(x), plus one bit for the second difference. Three checks of the specified strength give Q = q + 2^m H coefficient by coefficient. In particular we can use the approximation for differences as well as values. The Lean proof checks all these hypotheses on the supplied integers.

## 3. Split by low digits

At an input i suppose q(i) has exponent e < m. If the slope 2i + u is divisible by 2^t, t ≤ d, t ≤ m and d + t > e, then q has the same exponent throughout the class modulo 2^d about i. Expand

    q(i + x) = q(i) + x(x + 2i + u).

Both terms of the change are deeper than e for every x divisible by 2^d. The approximation transfers this to Q.

A **fixed cell** contains no supplied address and stays a fixed binary distance from each one. Add the exponents of those distances to e and subtract w. If the cleared value lies below the error precision E, this is the exact depth of every S in the cell. That cell eventually disappears from the zero reading.

A **continuing cell** contains a separated supplied address i. Let r sum the exponents of its differences from the other addresses. Under the checked precision bounds, its starting depth is h = r + e + d − w. The divided difference of F has exactly the factor required to give, within the cell, for every j ≥ 0,

    S(x) ≡ S(y) mod 2^(h+j)   iff   x ≡ y mod 2^(d+j).

The correction term in F is a polynomial, so its difference carries a factor x − y too. This is why the finite test can justify every later depth. From precision h onward exactly one of the two next input digits realizes any requested next output digit. The positions per period contributed by this cell then stay at 2^(⌊log₂ k⌋ + h − d).

Binary splitting proves coverage with no overlap. Before the starting depth or in very short blocks the code counts only those representatives actually in range. At any depth at least T, every compatible row matches exactly one entry in the list of continuing addresses. The procedure `follow` constructs each entry one digit at a time.

## 4. Why the temporary group doubles every other step

For q(c) of exact depth H put r(b) = ⌈b/2⌉. The following test is necessary and sufficient for H to be a global maximum over natural inputs.

- 2^r(H) divides 2c + u.
- If H is even, 2^(r(H)+1) does not divide 2c + u.

Under these conditions q(x) passes b zeros exactly when b ≤ H and x ≡ c modulo 2^r(b). For b ≤ H, compare the two factors in the change formula above. Outside the prescribed class both have the smaller exponent, so the product is too shallow. Inside, both have enough. At H + 1, the change is too deep to cancel the bit at H. For even H this uses the fact that the product of an integer and its translate by an odd integer is even.

Conversely, if the slope has exponent t below r(H), add 2^(H−t) to c. The change now has exact depth H and cancels the bit at H. If H is even and the slope is too deep, adding 2^r(H) produces the same contradiction. The proof extends shifts to the right of c to arbitrary natural rows by adding a multiple of the modulus.

On a region around c separated from every address, let M be w minus the constant sum of the other factors’ exponents. The exact condition for S gains this offset. It asks for b + M ≤ H and an ending shared with c through r(b + M) digits. The proof also checks that the correction and approximation errors are deeper than the peak.

| k | Region | c | H | M | Last b there |
| ---: | --- | ---: | ---: | ---: | ---: |
| 14 | 2 mod 8 | 138 | 15 | 4 | 11 |
| 29 | 2 mod 16 | 4114 | 25 | 6 | 19 |
| 46 | 10 mod 64 | 10 | 14 | 4 | 10 |
| 27 | 10 mod 32 | 10 | 14 | 4 | 10 |
| 91 | 10 mod 128 | 10 | 14 | 4 | 10 |
| 123 | 10 mod 128 | 138 | 15 | 4 | 11 |

At 14 swaps, from b = 6 onward there are exactly 60 positions outside that region. Inside there are 2^(1 + ⌊b/2⌋) through b = 11, then zero. At 29 the same expression runs from b = 8 through 19, with exactly 308 positions outside. The exemptions in the other four rows concern those particular regions only. Other fixed cells can disappear later.

## 5. One bit for future counts

Given k and C(b), look for the depth in its finite table strictly before stability. Retain one more bit telling whether b mod 4 is 1 or 2. If the count is already the permanent value, use T. Otherwise look for a matching entry with that bit. Lean checks that this returns min(b,T) for every b. Advancing this recovered depth gives the correct C(b+j) for any j. The six finite prefixes come from the same checked trees. The infinite tail follows from the stable-count theorem.

Necessity comes from the tie at 968 with different successors. For a common periodic bit f, the equal counts and different successors at 14 force f(6) ≠ f(7), f(8) ≠ f(9), and f(10) ≠ f(11). The tie at 46 forces f(9) ≠ f(11). Periods one and two fail immediately. Period three would require three mutually different Boolean values. At period four the constraints leave exactly 0110 and 1001. Flipping the bit is reversible.

This rule assumes the observer already has the swap limit and the exact count. It forecasts counts along the zero continuation. To reconstruct the specific row’s future readings, the separate `Cover.Given` result prices the individual positions that still fit.
