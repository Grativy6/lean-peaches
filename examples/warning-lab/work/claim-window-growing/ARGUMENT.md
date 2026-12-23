# How fast can the visible part grow?

[Reader](index.html) · [Guide and results](README.md) · [Replay map](MAP.md)

## About this study

22 December 2026 · Main-room Hearthline for Chris Pang. This study concerns observation under the original fixed-width labeled-run contract. Earlier results supplied the progression construction, the change in legal count over one step, and an estimate for the centered polynomial.

## 1. Define the observer

Fix k > 0. For n labeled runs let S(n) be the sum of the binomial coefficients in row n from index 0 through k. Use b as the index of the leading one, starting at zero at the low end.

For odd m > 0, L high digits after the leading one and d low digits, a false match requires

    n > k,   L ≤ b,
    0 < S(n) − 2^b < 2^(b−L),
    S(n) ≡ 2^b modulo 2^d m.

The strict interval forces the actual length and the high digits. The congruence covers both the low digits and all the fixed odd tests, using their least common multiple m. In particular the difference is a positive multiple of 2^d m. For k = 1 every candidate count in the interval occurs, since S(n) = n + 1. The necessary and sufficient condition is then

    L + d + ⌊log₂ m⌋ < b.

For general k, Covers(k,m,b,W) asks for a witness for every split L + d ≤ W. The existential choice of row follows the split. The separate question of matching every split with the same row is stronger.

## 2. A uniform construction

Put p = ⌊log₂ k⌋. Write U for m when k! and m are coprime, and for m times the odd part of k! otherwise. Changing n by U preserves S(n) modulo m. Indeed k! S(n) is an integer polynomial. After cancellation the powers of two in k! are units modulo the odd modulus.

Call exponent b attainable if at least one row gives S(n) ≡ 2^b modulo m. It is enough to search 0 through U−1. Even a saturated row is useful for choosing this residue. The eventual false witness is above k.

The earlier binary inverse on the address 0 modulo 2^p can supply the requested output modulo 2^d. Its row period divides 2^(p+d). Combining one successful binary address with an attainable odd address gives a progression of step

    s = 2^(p+d) U.

Take a representative r between 0 and s−1. Start at x = r + (2^L + 1)sk. Thus

    (2^L + 1)sk < x+1 ≤ (2k+1) 2^L s.

Define the charge c = p + ⌈log₂((2k+1)U)⌉. When k(L+d+c) ≤ b, the elementary estimate S(x) ≤ (x+1)^k gives S(x) ≤ 2^b. Move up this progression to the first row above the target. For the previous row y, with counts A = S(y), C = S(y+s), the earlier step bound gives

    (y+1)(C−A) ≤ sk C.

Since A ≤ 2^b and y+1 > (2^L+1)sk, this implies 2^L(C−2^b) < 2^b. It proves the desired interval. These are [fit and enough](MovingWindow.lean).

Within the stated budget, a false match therefore exists exactly when the odd remainder is attainable. The minimum setup cost for an individual exponent may be smaller. If we already have a hit x satisfying the size inequality, [next_exact](OneStepAway.lean) skips the search and uses x+s. It preserves the tested row residues as well as the count readings.

## 3. Why a faster guarantee must fail

Let k ≥ 2. Take two targets with exponents b and b+kg. Put q = 2^g. For a possible row n at the first target, center its input at X = 2n−k+3. The earlier polynomial P satisfies

    P(X) = 2^k k! S(n) = X^k + terms of degree at most k−2.

Write D = 2^k k!. An earlier coefficient estimate gives |P(X)−X^k| < cost(k) X^(k−2) for X large enough. The exponent cutoff [beginAt](CenterWindow.lean) makes X large enough even after multiplying cost(k) by 4q. The upper size estimate in the same file gives X ≤ 2^(⌊b/k⌋+p+4).

Ask for L ≥ ⌊b/k⌋+p+g+7 high digits. Then 2^L ≥ 8qX. The rounding error in the count and the lower-order polynomial terms each cost less than X^(k−1)/(4q), so

    2q |X^k − D 2^b| < X^(k−1).

The same bound holds at the next target with the corresponding Y. Multiplying the first inequality by q^(k−1) shows that qX and Y both satisfy the strict half-step estimate at D 2^(b+kg). Two distinct positive integers cannot do so. For u < v the difference v^k − u^k is at least v^(k−1). The two errors together are strictly smaller. Thus [the centers must agree](LockedCenter.lean),

    Y = qX.

If k is even, Y is odd. Every g ≥ 1 makes this impossible. If k is odd write k = 2r+3. Now Y = 2(n₂−r). For g ≥ 1+p+r+1 the second row must agree with r modulo 2^(p+r+1). Its count must agree with S(r) = 2^r modulo 2^(r+1). Requesting just r+1 low zero digits contradicts that. See [LowGuard](LowGuard.lean).

The required g and the extra low-digit charge are constants once k and the exponent progression are chosen. Take g a sufficiently large multiple of t and take b an arbitrarily large multiple of kt. Both exponents are in the progression. At least one corresponding split is impossible. Every rate strictly above 1/k pays for both splits eventually, even after any fixed deduction. Together with the lower construction this proves [the exact rate](SharedBudget.lean).

## 4. Which exponents are allowed?

For m odd, the target residues repeat with period dividing the totient of m. At exponent steps of t it suffices to check the first totient(m) indices. If a residue fails once, it fails arbitrarily late. The formal finite test is [canRead](CompleteRate.lean). For a combined modulus with a fixed power of two factor, charging that many more binary digits suffices. The [general theorem](AnyModulus.lean) includes rate zero and positive denominators.

For k = 24 the first three moduli are 2^17−1, 2^19−1 and 2^13−1. Each exponent reduces to a row smaller than its corresponding period, where every subset fits. The moduli are pairwise coprime and prime to 24!, so the reduced rows can be combined. Their product is 562,875,865,899,007. Every exponent is attainable. The general construction costs 59 places here.

Modulo 29 the powers repeat every 28 steps. The saturated rows realize exponents 0 through 24. Checking all 29 input residues rules out the remaining three. Including 29 raises the construction cost to 64. A progression of multiples of t avoids 25, 26 and 27 modulo 28 exactly when t is divisible by 4 or by 7. [TwentyNine](TwentyNine.lean) also states the exclusion directly for genuine hits.

At 4,199, the old constructed count leaves 5 modulo 29, while the power leaves 15. At 4,200, [a new false match](NextExponent.lean) agrees on all four remainders, the first 74 digits including the leading one and the last 43.

## 5. The three exact limits

The uniform construction proves a lower bound. To settle the exact budgets, for each split we supplied an ordinary witness row and checked its count directly, or supplied a proof that all possible rows miss. The upper argument needs completeness.

For each large prime p we work with the polynomial F(n) = 24! (S(n)−a), where a is the target remainder. At a possible n, F(n) = 0 modulo p. A list of checked polynomial identities starts at 1 and repeatedly squares and multiplies by X, reducing by F. After t steps the resulting polynomial R therefore evaluates to n^(2^t−1) at such a root. Here p = 2^t−1, so that value is n in the prime field. A final checked identity has the form

    U F + V (R−X) = product over r in the proposed list of (X−r) modulo p.

Every possible residue must lie in the list. A missing residue would violate this identity. The small modulus 29 uses direct enumeration.

To keep the arithmetic manageable the proof evaluates the integer polynomial discrepancies at base 2^192, including an explicit coefficient correction times p. Such evaluation alone could lose information through carries. [Packed](Packed.lean) requires a strict bound on the sum of the absolute coefficient values. A zero evaluation then forces the constant coefficient to vanish, and the same argument strips each successive term. The control using coefficients (−base,1) evaluates to zero but fails the required bound.

For the low digits we extend every possible row ending by both choices for the next bit and retain those meeting the next count test. [LowList](LowList.lean) proves completeness by induction. The Chinese remainder theorem then gives finite combinations of row endings. For each combination, take the first representative at or above the first row with S > 2^b. A verified lower bound on these representatives forces every candidate outside the high interval in each rejected split. We need no assumption about how large n might be.

The three complete classifications are [A](LastA.lean), [B](LastB.lean) and [C](LastC.lean). Their first failed budgets contain exactly 17 impossible splits in total. The lower budgets have a checked witness for every split. [Summary](SplitTotals.lean).

## Unresolved

The guaranteed rate quantifies over all large exponents on a progression. It need not equal the best rate on a selected subsequence or for a chosen allocation of digits. The exact bounds for the three finite experiments carry no claim of an exact formula for every b. The original warning problem still asks about equality with a power, a separate condition from matching these observations.
