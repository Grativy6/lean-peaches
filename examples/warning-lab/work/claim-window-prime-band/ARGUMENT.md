# The last pair and the prime triangle

[Experiment](index.html) · [Overview](README.md) · [Replay](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. The main room investigated which row and exponent residues can occur at a genuine hit. The interpretation of these observations uses the two published studies in Workshops 45 and 46.

## 1. A small triangle for primes near the allowance

Let Sₖ(n) be the legal count. For an odd prime p > k this count modulo p depends only on n modulo p. Cancel k! in the earlier integer polynomial identity. For a representative r ≤ k, every subset fits and the value is 2ʳ.

Set s = p − 1 − k. Index the remaining rows from the far end by j, so r = p − 1 − j. There is a single triangle T, independent of p, with

    2ʲ Sₖ(p − 1 − j) ≡ T(s,j) modulo p        for 0 ≤ j ≤ s.

Start with T(0,0) = 1. The right edge is 1 by Fermat’s theorem. The left edge alternates between 1 on even rows and 0 on odd rows. Indeed Sₖ(p) is congruent to Sₖ(0) = 1, and Pascal addition gives Sₖ(p−1) + Sₖ₋₁(p−1) = Sₖ(p). For interior cells the same addition gives

    T(s+1,j+1) = 2 T(s,j) − T(s,j+1).

For example the row at s = 4 is 1, −3, 9, −7, 1. The last 1 is already the saturated row k. [Triangle](RightTriangle.lean) · [Residue identity](Rim.lean).

## 2. Where can a missing power reappear?

Suppose the powers of two first return to 1 at p−1. The saturated rows give exponents 0 through k. A missing exponent has residue p−1−i with 1 ≤ i < s. At a row j < s the exact test for bringing it back is divisibility by p of the integer

    E(s,i,j) = (2ⁱ T(s,j) − 2ʲ) / 2^min(i,j).

This removes only factors invertible modulo the odd prime. Write T(s,j) = 1 + (−1)^(s−j) 2ʲ A(s,j). The corresponding unsigned triangle starts at zero, has left edge s modulo two, and adds its two parents. Its interior entries are positive. For j > 0 the correction in E has magnitude at least 2^max(i,j), strictly larger than the magnitude of the difference of the two base powers. At j = 0 the left-edge formula directly excludes zero. Thus E cannot vanish.

For s ≥ 2 the unsigned entries are at most 2^(s−2) by induction. Every prime restoring such a missing value therefore satisfies

    p < 2^(s−1) (1 + 2^(s−2)).

This leaves a finite list at each fixed s. When the powers return early, some positive return takes at most (p−1)/2 steps. For p ≤ 2k+3 the saturated rows then cover every target. [Exact alternative](FullCycle.lean) · [Entry bound](FiniteRim.lean) · [First six tables](Restored.lean).

At p = k+5, k ≥ 2 with a full cycle, the only restorations are exponent residue 9 at (k,p) = (6,11) and (8,13). At 24, prime 29 has no restoration. At 16, prime 19 leaves one missing residue, 17 modulo 18.

## 3. Two readings attached to a real hit

At k = 16 put X = 2n−13. The first reading is 2¹⁶ 16! S₁₆(n). The second is the earlier polynomial square fit H₈(X). [Sixteen](Sixteen.lean) checks the integer coefficients of both polynomials. If n is a hit other than 33 and S₁₆(n) = 2ᵇ, these readings must be

    2¹⁶ 16! 2ᵇ       and       floor(sqrt(2⁴⁸ 16! 2ᵇ)) + 1.

The earlier rounding bound has a size hypothesis, supplied by an earlier finite exclusion for non-halfway hits. Row 33 really is a hit and fails this later test. Ignoring that condition would make the procedure unsound.

For either polynomial F a step of size q times i, with q divisible by p, changes the reading by q i F′(n) modulo pq. The [integer remainder](Tangent.lean) proves this directly. When the slope has an inverse modulo p, it determines the next row digit. When the slope vanishes, the reading cannot see that digit.

At 19 the two residues together separate the original 19 addresses. At each address at least one slope can see the next digit. By induction the two readings agree exactly on equal row endings at every depth. [Filter19](Filter19.lean) enumerates just the surviving extensions and proves that an empty list rules out an exponent for later hits. At the stated full depth, at most one candidate needs an exact check.

At 17 only the pair 1 and 9 is tied in the first digit. At 1 the count slope vanishes and the fit slope is invertible. At 9 the count slope is invertible. Suppose two rows at these addresses agree to the current depth. First choose the next digit at 9 to match the count at 1. Then choose the digit at 1 to match the fit at 9. This second move leaves the new count digit untouched. Both choices are unique, and within either original address there is no other ambiguity. [TwinColumns](TwinColumns.lean) proves both directions at every positive depth.

A further restriction applies when trying to match both addresses at depth two or more. The stationary count at 1 forces 2ᵇ congruent to 2 modulo 289. This requires b congruent to 1 modulo 136. It is only a necessary test.

## 4. What changed at each observation?

The target exponent 72,761 satisfies that last necessary condition. The precomputed square root in [ControlPath](ControlPath.lean) is a proposed integer. Lean checks it against both neighboring squares. The verified list of surviving endings modulo 17, 289, 4,913 and 83,521 is respectively [1,9], [52,43], [43] and the empty list. The first base-19 test also fails.

These are sets of **possible rows under the readings so far**. They are not sets of true hits. At step two, 341 is another representative of the same class as 52. Removing one row does not remove the meaning 1. Removing every current representative of 1 is a minimal meaningful exclusion. The entire update at step three is meaningful but larger than necessary, since it also eliminates 332. Step four has no live witness and certifies no fact about a surviving row.

[LedgerBridge](LedgerBridge.lean) states those claims with the supplied definitions. [LastRival](LastRival.lean) separately connects the arbitrary-depth tied pair to the one-bit question in [the other study](../the-last-no/README.md).

## Unresolved

The triangle classifies the modular obstruction in its stated range. The coupled readings decide which endings survive a given precision. Neither result settles whether an additional hit actually occurs.
