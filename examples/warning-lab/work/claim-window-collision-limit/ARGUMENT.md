# How long can the tie last?

[Reader](index.html) · [Replay map](MAP.md) · [Seven questions](RETURN.md)

## About this study

22 December 2026 · Christopher D. Pang with Hearthline. A connection between Workshops 47 and 48 and the 16-swap study.

## 1. Keep the contract fixed

There are S = ∑ᵢ₌₀¹⁶ binom(n,i) possible subsets of labeled runs with at most sixteen swaps. For n > 16, one shared overflow warning adds one codeword to S. The minimum fixed width changes just when S is a power of two. For n ≤ 16 no overflow can occur. The symmetry row n = 33 gives S = 2³².

Seek a different row with S = 2ᵇ. Set X = 2n − 13. Two previously checked polynomials P and H have degrees 16 and 8. P is monic and P(X) = 2¹⁶ 16! S. H is the high part of the square root of 2³²P, scaled as an integer polynomial. The earlier estimate with its size bound and finite exclusion proves that every such row has

    P(X) = A = 2¹⁶ 16! 2ᵇ
    H(X) = V = floor(sqrt(2³² A)) + 1.

The estimate for H applies to a hit other than 33. Using it to reject row 33 would discard a real answer. [The control](Outcomes.lean) checks this exception.

## 2. Recover a row from two exact numbers

R = H² − 2³²P has degree at most 7. In monomials HⁱRʲ, assign costs 8 and 7 to the two factors. There are 22 monomials of cost at most 42 and 23 of cost at most 43. Look for coefficients satisfying

    X D(H,R) = T(H,R).

The left uses the smaller budget before the multiplication by X. Each side has degree at most 43 in X. Matching coefficients gives 44 linear constraints in 45 unknowns. [The survey](survey.py) proposes one integer solution. Lean checks the degree bounds and equality at 44 distinct inputs, hence the polynomial identity [for every integer](PairIdentity.lean). It also checks the original cancellation by interpolation at 17 inputs.

Evaluate D and T at (V,V² − 2³²A) and call the results d and t. A nonzero coefficient list alone would give no permission to divide. A separate [29 by 29 check](TwentyNineGuard.lean) proves D and T have no simultaneous zero modulo 29. On a row, t = Xd, so d is a unit modulo 29 and in particular nonzero. Recover X exactly and then n = (X+13)/2. The same cancellation proves that agreement of both readings modulo 29ʲ is equivalent to agreement of the row endings modulo 29ʲ.

For an arbitrary input pair the quotient need not be exact. [one_candidate](ReadingLimit.lean) checks the resulting candidate against the actual predicate. It does not accept the quotient on its own.

## 3. The last base-17 tie

Say that a fixed pair (A,V) is tied at positive depth j if two different endings modulo 17ʲ give both readings there. Put g = gcd(|d|,|t|), positive by the 29 check. The exact test is

    tied at j  iff  (A mod 17,V mod 17) = (15,2)  and  17ʲ divides g.

**Necessity.** Earlier work gives just one pair of distinct tied endings at each depth. They start at 1 and 9 modulo 17, so they give (15,2). Subtract their inverse equations. The difference of their X values is a unit modulo 17. Thus 17ʲ divides d, then t.

**Sufficiency.** In coordinates (V,V² − 2³²A) the starting pair becomes (2,6). The derivative matrix of (D,T) there is [[4,10],[11,8]] modulo 17. Its determinant is 7 modulo 17. If two inputs agree to j digits, their differences in the next digit map by that matrix. Equality of both outputs at the next level therefore forces equality of the new input digits. Induction gives at most one simultaneous zero at each depth above this address. The prior tied pair supplies one. A target satisfying both tests must coincide with that pair’s readings. Since 2³² is invertible modulo 17, equality transfers back to (A,V). [Local calculation](OneNode.lean) · [Both directions](ExactTie.lean).

The last tied depth is therefore zero at any other starting pair. At (15,2) it is the number of factors of 17 in g. In particular, a fixed pair eventually unties. Exponent 91 is a control for an omitted premise. Both inverse values vanish modulo 17, but the input starts at (9,9) and no row matches.

## 4. Can a wrong exponent pass every finite test?

For a polynomial F of degree m let F*(t,d) = ∑ᵢ Fᵢ tⁱ dᵐ⁻ⁱ. This expression also makes sense at d = 0. Form

    B = gcd(|P*(t,d) − A d¹⁶|, |H*(t,d) − V d⁸|).

Every modulus admitting a row with both readings divides B. Conversely, if B = 0, the leading term of P makes t/d integral. In detail, cancel gcd(|t|,|d|) from the homogeneous equation. The remaining denominator must divide the sixteenth power of the remaining numerator. They are coprime, so the denominator is a unit. A zero denominator would force t = 0 as well, already excluded. The resulting integer X gives both readings. [Full argument](Residual.lean).

For the proposed exponent target, the excess is strictly between 0 and 2V. An expansion at −29 excludes all X ≤ −29. A short interval check rules out −28 through 20 and X = 53. Parity forces X odd. Hence n = (X+13)/2 is a natural number greater than 16 and different from 33. See [ActualDomain](ActualDomain.lean).

Thus for each b and any fixed base p ≥ 2, the following are equivalent.

* There is a different row at exponent b.
* B = 0.
* At every depth j some row gives the target modulo pʲ, even if the row changes with j.
* There is a match at the least j with pʲ ≥ B+1.

This is a finite stopping bound. Computing B already decides the exponent. A search to that depth may cost much more. [FixedExponent](FixedExponent.lean) proves the equivalences.

In base 17 the counts at positive depths start with a possibly empty run of twos, then at most one survivor per depth. Once there is none, no further reading can restore one. On a miss the single-survivor phase can be empty. On a hit one remains forever after the ties end. Exponent 72,761 illustrates 2, 2, 1, 0. [Counts](ThreePhases.lean) · [Examples](Outcomes.lean).

## 5. Let someone see only the ties

Take an ordinary row and use its own readings. Write p for its last tied depth. A question at draw j asks whether two endings survive at depth j + 1. It returns A precisely when j < p. This is the instrument in [The Same Draw](draw/TheSameDraw.lean).

One must show that the possible thresholds really occur. For p > 0 take the tied ending above 1 at depth p+1 and add 17ᵖ. This preserves the tie through p but misses both tied endings at p+1. For p = 0 use the ending 0 modulo 17. In either case also require n ≡ 17 modulo 23. The two conditions can be met together arbitrarily far out by the Chinese remainder theorem. S is then 131071 ≡ 17 modulo 23, absent from the powers of two. These rows definitely miss. [EveryThreshold](EveryThreshold.lean) proves existence for every p and every lower cutoff.

If p is promised to lie in 0 through N, the reader can use the exact threshold game. [AskTheRow](AskTheRow.lean) proves the transfer for fixed tests and for adaptive positions with prescribed per-round limits. [Flexible](Flexible.lean) separately proves the minimax result for variable batch sizes in the threshold game. The [short handoff](RETURN.md) covers that experiment, the exact countdown and the certificate that survives a search.

## Unresolved

Unlimited row indices supply every tie length. Whether the much narrower exponent targets do so is a separate question. Even deciding each exponent does not settle all exponents at once.
