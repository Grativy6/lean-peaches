# Pass all three and still be wrong

[Uncover one more bit](index.html#edge) · [Main question](README.md) · [Proof and replay](MAP.md)

## About this study

22 December 2026 · Main-room Hearthline for Chris Pang. This study asks what the three successful filters can establish in isolation. The finite search in the main study first restricted the candidate rows using the lifting theorem. That earlier restriction matters.

## A 4,200-bit witness

At k = 24 let

    n = 456109440139776983982819608372378274937271173518458896
    b = 17 × 19 × 13 = 4199.

The [worked example](TwoRowsSameView.lean) proves that S(n) and 2^b have the same length. Each leaves remainder 1 modulo 131,071, 524,287 and 8,191. The leading 84 digits agree, and so do the trailing 42. At digit 85 from the left and digit 43 from the right, S(n) has a one where the power has a zero. Thus S(n) is strictly between consecutive powers of two.

[Reproduce the row](example.py) by fixing the 42 zeros first. The responsive branch starting at zero gives an address modulo 2^46. Require n to be a multiple of all three odd moduli. Take the first row in that common progression above the crossing of 2^4199. The 84 matching digits on the left were measured afterward.

## Every finite collection of such tests

Fix k > 0. Fix any finite collection of positive moduli, any number d of low digits, any number L of digits following the leading one and any lower bound N. There are n and b at least N with n > k such that

- the count S(n) is strictly greater than 2^b, with leading index exactly b,
- its leading L+1 digits agree with 2^b,
- its low d digits agree with 2^b,
- it agrees with that **same** power on every chosen modulus,
- adding the warning does not raise the width.

This is [family](LeadingDigits.lean). For a single combined modulus the proof works at every sufficiently large multiple of a fixed positive period. The number of leading digits and the requested lower bound affect the cutoff. The period can be chosen before either is specified.

## Construction

1. Take M to be the product of the moduli times 2^d. Write k! M = 2ᵃ z with z odd. No coprimality between k! and M is assumed.
2. On the earlier responsive binary branch, choose x with 2ᵃ dividing S(x). Pick a row class r congruent to x modulo 2ᵃ and zero modulo z by the Chinese remainder theorem.
3. On this class modulo k! M, the integer k! S(n) is zero modulo 2ᵃ and equals k! modulo z. For b ≥ a a multiple of the totient of z, k! 2^b has the same residues. Cancel k! against the full modulus k! M. The result is S(n) congruent to 2^b modulo M. [FalseAlarms](FalseAlarms.lean) proves the scaled congruence by induction from the neighboring binomial coefficients.
4. Write s = k! M and K = 2^L. Start far enough along the progression that n exceeds N, k and (K+1)sk. Choose b as above large enough to put the target above the starting count. The counts tend to infinity since S(n) ≥ n+1. Walk forward by s until the first crossing. Call the previous count A and the new one C, at rows y and y+s.
5. Counting memberships of individual positions gives (n+1) Sₖ₋₁(n) ≤ k Sₖ(n+1). Summing the increases over the s steps gives (y+1)(C−A) ≤ sk C. Since y+1 > (K+1)sk, we obtain K(C−2^b) < 2^b. That puts C inside the required leading block. [SmallSteps](SmallSteps.lean) and [LeadingDigits](LeadingDigits.lean) include the strict inequality and the actual leading index.

## What is being compared?

At general k, the comparison is between a legal count and a proposed power. That power need not be realized by any other row with this k. At **one swap**, every sufficiently large target 2^b is realized by row 2^b−1. [distinct_answers](TwoRowsSameView.lean) gives two actual rows with the same submitted readings and opposite warning decisions. Even the row numbers agree modulo every specified modulus and on the chosen low bits.

For a small replay with one swap take 4,194,303 and 4,208,191 runs. Their legal counts are 4,194,304 and 4,208,192. Both have 23 digits in binary, have the same first nine bits and last six bits, and agree modulo 7 and 31. Their difference is 13,888 = 64 × 7 × 31. Only the first row needs the warning bit. [Six controls and three falsifications](meter_controls.sh) check this example and the endpoints of the 24-swap comparison.

## Unresolved

An observer given the full row can recompute the count. The theorem limits a fixed collection of observations, and leaves room for adaptive tests and tests whose precision grows with the row. The main study supplies one such growing precision.
