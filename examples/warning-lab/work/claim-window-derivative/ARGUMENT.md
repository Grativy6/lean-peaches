# What three neighboring counts reveal

[Experiment](index.html) · [Guide](README.md) · [Lean and replay](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. All results below use labeled runs, a fixed-width code and a single shared overflow answer. The finite display and the general theorem have separate checks.

## 1. Keep the observation precise

Let k ≥ 1 and write S(n) for the sum of the binomial coefficients from zero through k in row n. Write P(X) for the monic integer polynomial giving k! S(n) at every natural number. Let f be the number of factors of two in k!, and D = f + d. Requiring d trailing zero bits in S is exactly requiring D in P.

A binary root z is a 2-adic integer with P(z) = 0. Its L-digit address means z modulo 2ᴸ, read from the low end. Let A(L) be the set of root addresses and B(L,d,N) the set of n modulo 2ᴸ reached by ordinary n ≥ N passing the zero test. Write C(L) for the size of B with k and d fixed.

Every root address occurs, even arbitrarily late. Take enough digits of the root to guarantee both the test and the address, then use periodicity on ordinary rows. The earlier support lemmas also make B independent of N. At least one root exists for every k ≥ 1. The low address 0 modulo 2^⌊log₂ k⌋ has odd response. The earlier inverse calculation there gives passing rows to arbitrary precision, so a sufficiently deep one lifts to a root.

## 2. What it costs to follow one root

Call q safe when every integer row n ≥ 0 passing 2q+1 zeros in P has at most q factors of two in P′(n). There is such a q for every positive allowance, supplied by the earlier resultant bound. A proposed smaller q can be checked by evaluating both polynomials on one whole period modulo 2^(2q+1). [Survey](Survey.lean) proves the finite test and an integer recurrence for those evaluations.

Assume D ≥ 2q+1. Hensel lifting puts each passing n on a root sharing its low q+1 digits. At each root z, the order h(z) of P′(z) is at most q. To see it, truncate z at 2q+1 digits, use safety and reduce the derivative back to q+1 digits.

If x shares those q+1 digits with z, Taylor expansion gives

    P(x) = (x−z) · (P′(z) + (x−z)u)

with u integral. The correction inside the brackets has strictly more factors of two than P′(z). Thus whenever x differs from z the order of P(x) is exactly the order of x−z plus h(z). The norm identity also covers x = z. Two roots cannot share those q+1 digits.

So an ordinary row passes if and only if it agrees with a unique root through

    e(z) = D − h(z)

digits. This is at least q+1. For each root, all such continuations pass. At L ≥ q+1, distinct roots give disjoint label sets. Each has all the digits past e(z) free, proving

    C(L) = sum over z of 2^max(0, L−e(z)).

Every choice has representatives past any finite cutoff. [ExactBalls](ExactBalls.lean) proves the equivalence, union and cardinality.

## 3. When the count is trustworthy

Let a be the first width where distinct roots have different addresses. Let H be the largest h(z). Below a, roots merge. Through width D−H the labels equal A(L). After D−H at least one root supplies two labels and no two roots share labels. At the stated deep precision, C(L) equals the root count exactly on

    a ≤ L ≤ D−H.

This explains the sharp upper endpoints d−1 at 14 and d−3 at 46 once the maximum orders are known.

At shallow precision mergers and extra labels can cancel. Define need(k,L) as the least depth at which the observed addresses equal A(L). Existence follows from eventual stabilization. The addresses shrink with d, always contain A(L) and project onto the shorter widths. Thus need is nondecreasing in L, and at every precision exact identification means both a ≤ L and need(k,L) ≤ d. For L + H > 2q+1 we have

    need(k,L) = max(0,L+H−f).

The proposed depth works by the deep formula. If positive, one less is still deep and already has extras. The strict inequality on L+H is used here.

The [finite test](Threshold.lean) uses u = max(0, max(2q+1,q+L) − f). It asks for the number of labels at (L,d), (L,u) and (q+1,u). The last is the root count, the middle the size of A(L). Equality of all three is necessary and sufficient. The test is finite even when its direct evaluation would be expensive. For k twice an odd number the earlier reversible square-fit labels obey the same criterion.

## 4. Recover the distribution from counts

Consider one root and the three widths W−1, W and W+1 in the counting range. Form twice the first count plus the third, then subtract three times the middle.

| Root’s status | Contributions | Result |
| --- | --- | ---: |
| Its label stays unique at all three widths | 1, 1, 1 | 0 |
| Its first split is on the last step | 1, 1, 2 | 1 |
| It has already begun to double by the middle | a, 2a, 4a | 0 |

The result is exactly the multiplicity at derivative order D−W. That is [from_three](ThreeWidths.lean). At the left boundary a triple may reach below the certified range. There is still a complete recovery rule. The quantity 2C(L)−C(L+1) counts the roots with e(z) > L, equivalently h(z) ≤ D−L−1. When that order threshold reaches q, all roots count and C(q+1) suffices. Consecutive cumulative counts give the entire histogram. The formal [sample function](Survey.lean) uses only ordinary integer computations.

## 5. Get the same information at practical widths

Set p = ⌊log₂ k⌋. Measure the change in S between r and r+2^(p+s), and let v be its binary order. If v ≤ 2s, the earlier stable-branch theorem says that two rows over r agree on their low v+t count digits exactly when their indices above r agree through t digits. On a root branch, change one input bit at a time at a sufficiently deep representative. The polynomial and the stable test must have the same last fixed digit, so

    h(z) + p + s = f + v.

This comparison uses an arbitrarily deep test only to establish the identity. For ordinary d ≥ v, the stable theorem itself gives e = p+s+d−v. A finite list covering every passing base address, with separate roots and verified stable branches, proves the count formula for L ≥ p+s at that modest depth. The [seed comparison](SeedPrices.lean) matches each root with exactly one list entry. The [two base lists](Examples.lean) work for (k,p,s,d) = (14,3,5,12) and (46,5,8,16) and all larger d. Raising d and L together preserves the count.

At s = 0 an odd response gives h = f−p. On a nonresponding address, flipping bit p+d preserves the next zero in a suitably deep representative. This forces h > f−p. The responsive addresses each have exactly one root, and the earlier binary zero count gives 2ᶻ such addresses for z zeros in the digits of k. [FirstLayer](FirstLayer.lean) proves this count. For k = 2ᵖ all addresses respond. Even at d = 0,

    C(L) = 2^(min(L,p) + max(0,L−p−d)).

The exact window is p through p+d. No extra depth is needed to separate the original p digits.

## Unresolved

The table reveals which costs occur and with what multiplicity. It does not identify a row with legal count exactly a power of two. A branch can pass every proposed finite test using different rows each time. Which branches can contain an actual later hit remains a separate question.
