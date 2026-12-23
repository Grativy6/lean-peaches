# Why a near miss can occupy a root

[Reader](index.html) · [Guide](README.md) · [Proof map](MAP.md)

## About this study

22 December 2026 · Main-room Hearthline for Chris Pang’s local warning-bit study. Room A’s separability result supplies the algebraic input. The existence of a later hit is never assumed when establishing separability.

## 1. A shorter statement of the problem

Let S(n) count subsets of size at most k from n labeled runs, including the empty set. For n > k there is a possible overflow. Adding one answer raises the optimal fixed width exactly at a power of two.

Write P(n) = k! S(n). The falling factorial expansion gives a monic integer polynomial P of degree k. A binary root is a zero of P in the 2-adic integers, equivalently a consistent choice of low digits modulo every power of two. We count distinct roots.

Throughout let k ≥ 16, p = ⌊log₂ k⌋, u = ⌊log₂ x⌋ for a row x, w = k(p+3) and

    T = (48p+128)k + 6p+24.
    d(x) = ⌈31ku/32⌉.

Call x a qualifying row if u ≥ T and 2^d(x) divides S(x). Every hit above the cutoff qualifies. The earlier lower bound on S at a hit gives at least ku−k(p+2) factors of two and 32k(p+2) ≤ ku. A qualifying row can still have an odd factor.

The claim is that each qualifying row must occupy a distinct binary root. We prove two statements. First, each such row follows a root for at least 29ku/32 places. Second, two rows following the same root that far would force a nonzero integer smaller than a power of two dividing it.

## 2. What Room A bought

The earlier proof used the first hypothetical hit to prove that P was prime over the integers. That demanded a large preliminary interval. Room A proved P has distinct roots over characteristic zero. In particular, P and P′ are coprime over the rationals. That is enough to make the following construction injective.

Put R = w+k+4, J = R(2k−2)+1 and q = R(2k−1). Choose integer polynomials A,B with coefficients from 0 through 2ᴶ−1 and degrees at most k−2 and k−1 respectively. Form

    A P + B P′.

If two pairs give the same polynomial, P divides the difference of the B polynomials times P′. Apply rational coprimality. The difference has degree less than k, so it vanishes. The difference of the A polynomials then vanishes too.

We have 2k−1 input coefficients. Record just the 2k−2 positive-degree output coefficients, padding by zeros. Each has absolute value at most 2^(J+w+k+2) by the earlier coefficient height for P, its derivative bound and the number of summands in a product coefficient. Signed encoding takes J+R places. Since

    (2k−1)J > (2k−2)(J+R),

two pairs match on every positive degree. Subtract. Injectivity forces a **nonzero** integer c of magnitude at most 2^q with c = A₀P + B₀P′. This step uses no division by an integer leading coefficient. See [SharedFactor](SharedFactor.lean) and [SmallConstant](SmallConstant.lean).

At any ordinary row where 2^(2q+1) divides P, the derivative cannot also vanish modulo 2^(q+1). Otherwise that power would divide c. This is the safety hypothesis of the earlier derivative window, now supplied before asking whether there are any hits.

## 3. Paying for the common address

For u ≥ T we have 16q ≤ ku and 32k(p+2) ≤ ku. Indeed, w ≥ 7k, 4R ≤ 5w and T ≥ 40w. A qualifying row easily meets the 2q+1 threshold. Write f for the binary order of k!, and h(z) for the binary order of P′ at a root z.

The earlier derivative window puts the row at exactly one root z, agreeing through f+d(x)−h(z) digits. Since h(z) ≤ q, this is at least 29ku/32. There is a first width separating all roots, no larger than q+1. Equality of the two rows’ labels at that width puts both on the same root.

For two qualifying rows x < y in that situation, take a to be the lesser of their guaranteed precisions and let v = ⌊log₂ y⌋. Then

    2ᵃ divides y−x,     32a ≥ 29ku,     a ≤ v.
    2ᵇ divides P(y),    32b ≥ 29kv.

Here b may be taken as d(y). The next argument uses just these statements and the size of x. In particular it never asks for the odd part of S(x) or S(y).

## 4. A single scale for all distances

Set t = ⌊v/(5u)⌋. The displayed bounds force t ≥ 2 and

    5tu ≤ v,     2(v+1) ≤ 15tu.

Choose degree D = 4kt, number of vanishing conditions m = 6t and input size L = 3((D+1)(2p+5)+2). Write H = L+1. The earlier weighted remainder construction supplies integer polynomials A,B of degree at most D, coefficients bounded by 2ᴴ and at least one nonzero. For every i < m,

    P divides A⁽ⁱ⁾ + X B⁽ⁱ⁾,

where the superscript means Hasse derivative, the coefficient of the corresponding Taylor power. The counting inequality in that construction reduces here to

    (L + L/3) k · 6t < 2L(4kt+1).

The two sides differ by 2L. These A,B are a fresh pair, unrelated to the constant certificate of section 2.

## 5. A low coefficient limits the number of vanishing terms

The Wronskian W = A′B − AB′ is nonzero by the earlier multiplicity argument at k distinct algebraic roots, since D < (k−1)m. Each coefficient of W has magnitude at most 2^(2H+2D+2). This uses the derivative coefficient bound and at most 2D+1 terms in any product coefficient.

If the first t+1 Taylor coefficients of A + yB vanish at x, W has a root of multiplicity at least t at x. Factor

    W(X) = (X−x)^t X^i Q(X),     Q(0) ≠ 0.

The coefficient at degree i has magnitude at least x^t, even if the constant coefficient of W vanishes. But

    2H+2D+2 = (48p+128)kt + 12p+46 < tT ≤ tu.

This is impossible. Thus some Hasse derivative at order j ≤ t gives a nonzero integer Z when evaluated at x. [LowWitness](LowWitness.lean) checks the low coefficient argument and [OneScale](OneScale.lean) the choice of parameters.

## 6. The contradiction

Define E = D(u+3)+H+(v+1)+1. The earlier value estimate gives |Z| ≤ 2^(E−1). The scalable construction and the bounds on v give

    2E ≤ (8k+17)tu,
    32E ≤ 29kv,     E ≤ 5ta ≤ a(m−j).

For the middle inequalities, 16(8k+17) ≤ 145k exactly when k ≥ 16 among nonnegative k. Now expand the chosen Hasse derivative about y. Its Taylor terms of degree less than m−j are multiples of P(y) by the divisibility conditions. Higher terms contain at least m−j copies of x−y. Every term is divisible by 2ᴱ. A nonzero Z cannot satisfy both bounds.

Consequently two qualifying rows cannot share their first separating label. Their total number is at most the root count, hence at most k. Every verified missing root reduces the ceiling. This argument applies on the whole infinite tail. [SameSlot](SameSlot.lean), [NearMiss](NearMiss.lean) and [OnePerRoot](OnePerRoot.lean) contain the formal chain.

The old exponent is at least 6kw. The new one is at most 48w. Thus the ratio of old to new is at least k/8. The integer 48 is optimal for bounding this particular explicit T by a constant times w, since k = 8,192 defeats 47. This comparison gives no optimality claim about other constructions.

## 7. Closing the finite interval

For each of the 25 even allowances between 16 and 64 the older binary branch calculation succeeds with budget 32. There are 998 branches overall. The finite check verifies each list against its defining search. Fifteen representatives per branch cover every possible hit below 2^(p+32766), by the earlier lifting theorem. The new T lies below this exponent for every allowance in the interval. More precise individual screens for some allowances remain available separately.

Remove positions with n ≤ k and the known halfway hit. For t = 17, 19, 13, the modulus 2ᵗ−1 shares no factor with k!. We may reduce the input n before computing S(n) modulo that modulus. A power of two leaves a remainder with exactly one binary one, since 2ᵗ is congruent to 1. It takes only one failure to exclude a candidate.

The [formal test](FirstPages.lean) checks that every remaining position fails at least one modulus. The [integer audit](survey.py) further counts how the tests split the positions. Of the 29 that pass the first two checks, each has a reduced row at most k both times. The tiny rows force a pass by saturation. Every one fails at 13. [SmallEcho](SmallEcho.lean) proves the saturation mechanism and a worked example. [Through64](Through64.lean) then uses the earlier all-row odd proof to include odd allowances.

## Unresolved

A branch count limits the number of rows that could still qualify. The bound cannot establish which roots have such rows. The finite tests eliminate the specific earlier candidates. No completeness claim about these three remainders on arbitrarily large rows follows.
