# Why the next digit can matter forever

[Reader](index.html) · [Claim guide](README.md) · [Lean map](MAP.md)

## About this study

22–23 December 2026 · Hearthline. The central question is which fixed powers of two can be imitated to any finite precision by a row count. Keep the choice of precision outside the choice of the row.

## 1. One quiet address

Let A(b) = M × 2ᵇ with M = 2¹⁶ × 16!. The earlier count polynomial P satisfies P(2n − 13) = M S(n), with S counting subsets of size at most 16. M is a unit modulo 19. Multiplying the readings by M loses no digit.

Powers of two modulo 19 repeat every 18 exponents. For exponent residue 17 no row works. Every other residue has a match. Except at residue 5 we can choose a first row digit with nonzero derivative. A lift by 19ʳ times a new digit changes only the next count digit by that digit times the derivative, modulo 19ʳ⁺¹. This gives a match to every requested precision on all those branches.

Residue 5 can only use rows of the form n = 5 + 19t. At this address the derivative vanishes modulo 19. The following identity holds in the integers.

    P(38t − 3) = 32M + 361 F(t)
    F(t) = 4t + 13t² + 19 E(t).

[The integer coefficients](Bend19.lean) were proposed by direct expansion and checked by degree and 17 samples. The next digit of the count is forced. The order of two modulo 361 is 342, so the exponent now has to be b = 5 + 342j.

For d more digits the normalized question is whether V(j) = (A(5 + 342j) − 32M)/361 is in the image of F modulo 19ᵈ. The order of two modulo 19ᵈ⁺² is exactly 342 × 19ᵈ. This follows by lifting the exponent at 2¹⁸ − 1, which contains one factor of 19. Thus j ↦ V(j) is a permutation of the residues at each depth.

## 2. Completing the square without discarding the perturbation

[SquareChart](SquareChart.lean) works for F(x) = a + bx + gx² + pE(x) whenever 2g has a multiplicative inverse modulo p. The proof uses finite congruences throughout.

First, a map f(x) = b + mx + pR(x), with m invertible modulo p and R respecting congruence, preserves **exactly** which inputs agree modulo every power of p. To reach a target w, correct a guess x by adding u(w − f(x)), with um ≡ 1 modulo p. Each correction gains at least one digit. The proof also shows that the correction cannot identify two formerly distinct input residues.

Apply this to F′ to find a unique center c modulo pᵈ with F′(c) ≡ 0. Expand at c.

    F(c+x) = F(c) + F′(c)x + (g+pR(x))x².

Solve 2gz + pgz² ≡ R(x) modulo pᵈ by the same correction. Then the coordinate y = x(1+pz) gives

    F(c+x) ≡ F(c) + gy²   modulo pᵈ.

The correction as a function of x still respects congruence. Consequently the coordinate change is itself of the first form with linear coefficient 1. It is onto and preserves agreement at every lower precision. Every square in the transformed image is genuinely attained.

## 3. The exponent has a distinguished position too

Write c_d for the center of F and j_d for the unique residue with V(j_d) ≡ F(c_d) modulo 19ᵈ. Both sequences keep their earlier digits. The [exponent test](FirstChange.lean) is

    S(n) ≡ 2^(5+342j) modulo 19^(d+2) for some n
      if and only if 2(j − j_d) is a square modulo 19ᵈ.

To see where 2 comes from, take two indices equal modulo 19ʳ. The first difference of V equals 7 times the difference of the indices modulo 19ʳ⁺¹. This follows by expanding the powers, starting at 2³⁴² ≡ 1 + 3 × 361 modulo 19³. The quadratic coefficient 13 has inverse 3 modulo 19. Their product 7 × 3 gives 2 modulo 19.

For an odd prime power, the square decision depends only on the first nonzero digit and its position, if there is one. A unit square lifts uniquely from each of its two nonzero roots. A multiple of 19 must be divisible by 19² to be a square at two or more digits. Remove those two zeroes and repeat. Zero at the requested precision always qualifies. This proves that retaining the first difference is enough.

Exactly one class remains unsettled at depth d + 2, represented by 5 + 342j_d. Its 19 children have differences from the distinguished digit covering all 19 possibilities. When d is even, nine differences give permanent matches, nine fail immediately and one stays open. When d is odd, all eighteen nonzero differences fail. The one surviving child remains open. Both eventual outcomes really occur above each open class by [OnlyCorner](OnlyCorner.lean).

## 4. Why a fixed exponent eventually leaves

A nested sequence of exceptional residues might describe a natural number. We need to rule that out. A second polynomial identity does it.

Let Q be the [degree-15 integer polynomial](ObstructionData.lean) obtained by finding an integer linear dependence between the remainders of 1, P, …, P¹⁵ on division by P′ after clearing denominators. This gives Q(P) = P′G with G of degree 225. The actual identity [checked in Lean](Identity19.lean) is

    2 Q(32M + 361 F(t)) = 19 F′(t) G(38t − 3).

It has degree at most 240. Equality on 241 different integers settles it everywhere. This check is independent of how the coefficients were found. At a center the right side vanishes to any requested precision if the center is lifted far enough. A fixed b on the exceptional path would force Q(A(b)) to be divisible by arbitrarily high powers of 19, hence zero.

But 2 has period five modulo 31. The residues of Q(A(b)) for b from 0 to 4 are **30, 24, 20, 28, 19** modulo 31. None is zero. No fixed natural exponent can follow the open class forever.

We can also read the verdict directly from Q. At 32M its slope is 8 modulo 19. In the translated square coordinates the first nonzero digit of Q has multiplier 8 × 13 ≡ 9, itself a nonzero square. The factor 361 shifts the leading position by two. For b ≡ 5 modulo 18, the first two digits of Q distinguish the failed second-digit test as well. [SquareSignal](SquareSignal.lean) proves the count criterion at every positive depth.

* b ≡ 17 modulo 18 fails at depth one.
* For b ≡ 5 modulo 18, remove all factors of 19 from the nonzero signed integer Q(A(b)). If the number removed is even and the remaining residue is a square modulo 19, every depth passes. Otherwise the first miss occurs one place beyond the removed factors.
* Every other residue passes at every depth.

The [limited reader](Screen19.lean) evaluates powers modulo the requested precision. It does not need the full integer 2ᵇ. The [stopping rule](Stop19.lean) is the unrestricted mathematical version.

## 5. Counting the losses

Let T(d) count distinct square residues, including zero, modulo 19ᵈ. The nine unit digits and the two-zero reduction give

    T(0) = 1,   T(1) = 10,   T(d+2) = 9 × 19^(d+1) + T(d).
    40 T(d) = 19^(d+1) + (21 if d is even, 39 if d is odd).

At precision d + 2 there are 16 × 19ᵈ⁺¹ matches from the ordinary exponent classes, and exactly T(d) from the exceptional one. For a period L = 18 × 19ᵏ at precision k + 1, exactly ⌊79L/720⌋ classes fail at that precision. The first digit case k = 0 is checked separately.

Every consecutive window of L exponents sees every class exactly once. Only one can fail later. Thus the final rejection count is the floor above or one more. [Windows19](Windows19.lean) proves that both occur. For arbitrary n > 0, the absolute difference between the rejection count and 79n/720 is at most 2 + 9(⌊log₁₉ n⌋ + 1), uniformly in the start. Round to the nearest number of blocks at each scale and add or remove at most nine. A separate [scaled error estimate](Frequency19.lean) gives uniform density 79/720.

## 6. A perfect imitation at every depth

At b = 1,031 the normalized first digit has two simple roots t = 11 and 15. These correspond to n = 214 and 290 modulo 361. In each root class the next digit is uniquely determined by one more digit of the normalized reading. The scale factor 361 in the count against 19 in the row shift leaves one unconstrained high row digit. Thus at depth d ≥ 3, two prefixes of length d − 1 each admit 19 endings. At the next observation just one ending from each prefix can extend.

[Histories19](Histories19.lean) requires normalized representatives below 19ᵈ, a matching count and agreement with every previous ending. It proves there are exactly two such notebooks. A fixed natural row giving all those digits would have an exactly matching count, since a nonzero integer difference cannot be divisible by arbitrarily high powers of 19.

The independent constraint from the earlier square-root estimate requires the polynomial H(2n − 13) to equal ⌊√(2³² A(b))⌋ + 1 for a hit other than 33. At b = 1,031 the only possible first row digit is 5, giving H(−3) ≡ 7. The required digit is 13. [Blind19](Blind19.lean) checks both readings and rules out equality, including the small rows and the known central row.

## Unresolved

One can classify every possible reading on a single meter and still miss exact equality. To finish allowance 16 we need an argument over all exponents together or a genuine extra row. The second meter distinguishes this example. A uniform exclusion has yet to be proved.
