# When every finite reading passes

[Reader](index.html) · [Guide](README.md) · [Proof map](MAP.md)

## About this study

23 December 2026 · Main-room Hearthline for Chris Pang’s local CLEAN PEACHES investigation. This argument keeps the number of swaps k and the target 2ᵇ fixed while the requested precision changes.

## 1. What the observer is promised

Let S(n,k) count all subsets of at most k out of n distinct runs. Realization means some n > k has S(n,k) = 2ᵇ. An observation at depth d in base m compares these two integers modulo mᵈ.

For a finite nonempty set B of bases at least two, [EveryMenu](EveryMenu.lean) treats two rules.

* **Fresh rows.** At each depth one row n > k must pass all bases.
* **Consistent endings.** A single increasing sequence of rows works through all depths. Each later row agrees with each earlier row modulo every earlier modulus, and so does its count.

At k ≥ 2 even the second rule admits false targets. The sequence can consist entirely of non-hits and can exceed any prescribed lower bound at each step. [Schedules](Schedules.lean) also permits different requests in different bases on every turn. Read the pre-existing sequence at indices at least as large as each requested depth and strictly beyond the preceding index. Previous endings survive.

This gives no contradiction with the fact that a fixed integer divisible by arbitrarily high powers of m is zero. The integer S(n,k) − 2ᵇ is changing.

## 2. One odd base can contain many prime factors

Write the product of the bases as 2ˢp with p odd, including p = 1. Matching powers of that product is sufficient even when the original bases share factors.

Fix k > 0 and an anchor row a ≥ k. Put F = k!. An earlier polynomial recurrence, reused in [Anchor](Anchor.lean), gives

    F S(a+x,k) = F S(a,k) + Bx + x²R(x)

for natural x with integer coefficients and B > 0. Indeed the first column that adds a linear term has coefficient 1, and each later step multiplies the prior polynomial by a positive integer and adds a polynomial with nonnegative coefficients.

Choose B = DU with D odd and U invertible modulo p. One choice takes all odd factors of B into D. If B is already coprime to p we may take D = 1. Substitute x = FDpt and cancel F in the exact integer identity.

    S(a+FDpt,k) = S(a,k) + D²p G(t)
    G(t) = Ut + p F t² R(FDpt).

Thus every target y congruent to S(a,k) modulo D²p can be matched to any depth in p. To see it, put w = (y − S(a,k))/(D²p). Pick v with vU ≡ 1 modulo p and replace a guess t by t + v(w − G(t)). Each correction gains a digit, because the nonlinear part is p times a congruence-preserving function. The same observation gives uniqueness of t modulo pᵈ at each depth. That forces the guesses to be compatible as precision increases. Natural representatives suffice. [OddRoom](OddRoom.lean) handles the exact price D²p.

## 3. Binary digits, then all bases at once

Let h = ⌊log₂ k⌋. The earlier binary inverse gives a t modulo 2ᵈ such that S(2ʰt,k) agrees with any supplied y modulo 2ᵈ. Its response at row address 0 is odd. The chosen row is unique within that column modulo 2ʰ⁺ᵈ, and its ending at a lower precision is the earlier choice.

Let y = 2ᵇ. At observation depth d require the binary solution to agree through b+1+sd digits. For the odd side retain the odd part of k! as a multiplier on the input modulus pᵈ. This clears the denominator in transferring the count to a different row representative. [BinaryRoom](BinaryRoom.lean) proves the two transfer rules.

The two resulting input moduli are coprime. The Chinese remainder theorem supplies one row in both classes. Add any multiple of the combined input modulus to go above a chosen lower bound, above the preceding row and above 2ᵇ. Both sets of observations persist. [Together](Together.lean) checks all earlier row endings too.

Every such count is larger than 2ᵇ, since S(n,k) ≥ n+1 for k > 0. It still has remainder 2ᵇ modulo 2ᵇ⁺¹. Every higher power of two would give zero there. Thus even the actual rows chosen for the imitation are guaranteed non-hits.

## 4. Ruling out a different exact row

Take any real hit a with S(a,k) = 2ᶜ. In particular a = 2k+1 and c = 2k work. Euler’s theorem gives a positive t with 2ᵗ ≡ 1 modulo the odd number D²p. Every b = c+tj therefore works in the construction above.

For k ≥ 2 the previous [finiteness result, used in Beyond](Beyond.lean) provides a cutoff N above which no hit exists. Monotonicity makes any exponent at least S(N,k) impossible. Multiply t by a sufficiently large integer, and by any prescribed positive stride. Every positive step then lands beyond the cutoff. This leaves a complete infinite subprogression of impossible targets, still matchable at every finite depth. This part is an existence argument. It does not calculate N.

At k = 1, S(n,1) = n+1 realizes every b ≥ 2. At k = 0 the only count is 1, and arbitrary precision distinguishes it from every other target. This proves the boundary in the range b ≥ 2k. An actual hit also admits a consistent increasing sequence of matching rows by using the progression at j = 0. At k = 0 and b = 0 one may take powers of the product of the bases.

## 5. Seven explicit families without the unknown cutoff

Use bases 2, 17, 19, 29, 37, 43 and 113. The product of the odd ones is 1,684,027,361. At every even k from 14 to 26 the coefficient B at a = 2k+1 is coprime to that product. Moreover 2⁵⁰⁴ leaves remainder 1 there.

Take b = 2k + 4,032 + 5,544j. The shift is 504(8 + 11j). Thus the candidate always passes the seven-base construction. Modulo 66 the shift is 6. In base 67 the required digit is therefore 2^(2k+6) modulo 67. No row gives that digit. Checking rows 0 through 66 suffices because k! is invertible modulo 67 and the count is polynomial after clearing it. [SevenBases](SevenBases.lean) proves the exclusion for every j, entirely separately from the general cutoff.

The [example builder](survey.py) uses exact integer arithmetic. It proposes a binary solution by doubling precision, then checks the resulting ordinary binomial sum. It lifts the six odd readings together. For each allowance it saves the binary ending and the final odd correction. Reduction recovers the whole displayed history. The browser reconstructs the row by adding a full combined period and checks its count again. The examples illustrate the statements. The Python and JavaScript implementations are outside the Lean proof.

## 6. How to restore certainty

For a **proposed target**, a uniform row bound at arbitrarily high matching depths already implies existence. Below a bound N, choose the modulus larger than S(N,k) and the target. Congruence then implies equality. Equivalently, an impossible target forces every sufficiently precise match beyond each fixed row bound. [Tether](Tether.lean) states both directions, even without increasing rows.

For a **supplied row**, let M = mᵈ > 2ᵇ. Given a matching low reading, ask if S(n,k) ≥ M. A no certifies equality. A yes excludes it. The comparison must be available as additional evidence.

Why can one need that extra bit? Take a true row a and add k! × 2ᵇ⁺¹ × M. This preserves the visible row ending and every forward count modulo M, for all offsets. The new count is strictly larger than 2ᵇ and retains the same low b+1 binary digits, so it is a non-hit. The existing readings alone cannot distinguish these two cases. [HighBit](HighBit.lean) proves the exact label requirement for positive k at a realizable target.

## 7. A lost digit can be temporary

For p coprime to k!, group the rows by their address modulo p. Choose a representative a ≥ k and expand at a+pt. If B has an inverse modulo p, any later target digits are attainable once the first agrees. If p divides B, two count digits are already fixed. After removing p² from the difference of the cleared counts the next expression has the form

    (B/p)t + Ct² + pE(t).

If C vanishes modulo p and B/p is a unit, every later digit is available. If 2C is a unit, completing the square by the earlier digit-preserving coordinate change yields the exact translated-square test. If neither condition holds, these two conclusions do not apply. A second row address with the same initial count could also change the conclusion, so the specialized rules check every competing address.

[Recovery](Recovery.lean) gives all-depth criteria for k = 18 at 19 and k = 22 at 29. At k = 22 the three square addresses are 1, 4 and 13. At address 6 every exponent 6 + 812j matches at every depth. At k = 26 the analogous address 17 accepts 17 + 1332j at every base-37 depth. [OneMoreChoice](OneMoreChoice.lean) checks both the late failures and the successful second meters.

## Unresolved

This excludes a strategy for finishing the classification using only a fixed finite set of low-digit observations. It leaves open growing the set with the exponent, adding independent measurements and using real size or global relations among rows.
