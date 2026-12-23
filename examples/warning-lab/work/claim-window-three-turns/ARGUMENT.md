# How to use a prime with three possible answers

[Experiment](index.html) · [Summary](README.md) · [Source map and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The notation and prices below use the same fixed-width labeled-run contract as the preceding studies.

## 1. Which answers does the label permit?

Let \(m>0\) and \(0\le a<m\). All exponents with label a are \(b=a+mj\) for natural j. Suppose \(2^d\equiv1\pmod q\), where \(d>0\). The least positive number of steps of size m needed to return to the same exponent residue modulo d is

$$ T=\frac{d}{\gcd(d,m)}. $$

Indeed, writing \(g=\gcd(d,m)\), we have \(d\mid mt\) precisely when \(d/g\mid(m/g)t\), hence precisely when \(T\mid t\) by coprimality.

The set of possible power readings is exactly

$$ \left\{2^{a+mi}\bmod q\ \middle|\ 0\le i<T\right\}. $$

Every continuation j has the same reading as its remainder modulo T. Conversely, every listed i gives a genuine exponent with the required label. A supplied period d need not be minimal. This formula still gives the exact image, possibly with repetitions. At 11,503 we also prove that the three readings differ and no shorter positive return step works. See [Turning](Turning.lean) and [ReadingBits](ReadingBits.lean).

### More than one prime

For an allowance \(k\ge2\), take any finite prefix of primes \(k<q\le Q\), choosing valid positive periods \(d_q\). Put

$$ T_*=\operatorname{lcm}_{q}\frac{d_q}{\gcd(d_q,m)}. $$

It is the least positive step count guaranteed to restore all these exponent residues. A common matching row and exponent exist exactly when there is **one** \(i<T_*\) such that for each q, some \(x_q<q\) gives \(S_k(x_q)\equiv2^{a+mi}\pmod q\).

To see the reverse implication, combine the \(x_q\) by the Chinese remainder theorem. The low base-q digit of the row determines the count modulo q because every lower binomial index is smaller than q. The earlier row assembly theorem therefore supplies a common row. For the forward implication, reduce the single exponent’s index modulo \(T_*\). Fermat’s theorem gives one always available period \(q-1\). [one_index and finite_test](Turning.lean) prove both directions, including the empty prefix.

This criterion charges for every possible continuation of the same question. Choosing i independently inside the loop over q would change the claim.

## 2. The last label through 11,502

From here on the allowance is 16. Let \(A=\{0,\ldots,16,32\}\).

    P = M₇₀ = 79211881234889091923261227200
    M = M₇₁ = 5624043567677125526551547131200
    z = 16 + 18P = 1425813862228003654618702089616

[EarlierCap](EarlierCap.lean) rechecks the previous argument through 70 with every used prime at most 9,857. This restriction is *earned from the bounded prefix*. It needs no assumption that every prime of a particular period was available. Every surviving b now has \(b\bmod P\in A\). Each of the eighteen labels has 70 additional copies at the larger period.

For every prime q above 16, an exhaustive image table needs only the first q rows. The table constructors take exact binomial sums and the Lean proofs check all the rows using a packed Pascal recurrence. An overestimate would be sufficient for excluding a position. The [independent calculation](survey.py) verifies image equality as well.

Of the 1,381 earlier prime tests, 18 have \(71\mid q-1\). Their periods divide M. [TurnTables](TurnTables.lean) eliminates 1,259 of the 1,260 additional positions with these panels. Only z remains.

### Why z really survives

A missing rejection would be weak evidence. The lower direction supplies actual compatible witnesses. At the 18 relevant primes the table records an admissible row for \(2^z\). For every other prime, let L be the product of the corresponding \(q-1\). By construction \(71\nmid L\). Pick \(t\equiv18\pmod{71}\) and \(t\equiv0\pmod L\), and take \(b=16+Pt\).

At every other prime, this exponent gives the same power reading as 16. Row 16 is a witness. At the 18 relevant primes, b still has the desired label z and the periods divide M. The row assembly theorem combines the choices. It can also force an odd count larger than one by imposing a compatible binary ending on the row. [unlimited](Price71.lean) gives arbitrarily late false records. The [three explicit examples](witnesses.json) are separate finite computations.

## 3. The prime we had skipped

At \(q=11503\), the checked return period is 5,751. Its gcd with M is 1,917. A whole step M advances the exponent residue by 1,917 modulo 5,751. Three steps return.

| Turn | Exponent residue modulo 5,751 | Power modulo 11,503 |
| ---: | ---: | ---: |
| 0 | 1,069 | 10,441 |
| 1 | 2,986 | 2,387 |
| 2 | 4,903 | 10,178 |

None occurs among the possible count remainders. That excludes every \(b\equiv z\pmod M\). The original labels all have exact witnesses, rows 0 through 16 and row 33. They cannot be excluded by any prime. [explicit_cutoff](Price71.lean) states the complete equivalence using the binomial sum.

The same price holds through the LCM endpoint 82. The steps at 73, 79 and 81 have upper certificates whose primes fit the new cutoff. For the lower direction, forcing any of the larger restrictions would force the one at 71 by reduction. Each member of A is smaller than M. The proven failure through 11,502 therefore applies to those larger restrictions too.

## 4. What if the earlier passes are remembered?

The previous section considers the label alone. With the earlier pass history there are exact deadlines for each turn.

| Turn | Last passing cutoff | First failure | Missing residue at that prime |
| ---: | ---: | ---: | ---: |
| 1 | 162 | 163 | 62 |
| 2 | 1,620 | 1,621 | 5 |
| 0 | 11,502 | 11,503 | 10,441 |

For the upper directions, the periods at 163, 1,621 and 11,503 divide \(3M\). Their count images lack the indicated values. For the lower directions, turn 1 has a direct witness through 162. Turn 2 uses one adjusted exponent and supplies row residues through 1,620. Turn 0 follows from the common record through 11,502 because the prime 1,621 already forces this turn. The verification covers all intervening primes, including those outside the 18-table list. Monotonicity handles all earlier cutoffs. [Branches](Branches.lean) gives the complete timeline, and [SameIndex](SameIndex.lean) translates it to future readings at 11,503.

For a given cutoff and the label z, suppose the receiver is told only that the earlier tests passed. Correctly naming the power reading requires a distinct codeword for each remaining value. Conversely an injection of the remaining set into the available names gives a decoder on those names, with an arbitrary default elsewhere. [exact_bits](ReadingBits.lean) establishes the three prices before elimination. Once no record can pass there is no input to decode. Every reading under consideration is absent from the final count image, so the decision to reject needs no additional message about the reading.

## 5. A control with the quantifiers reversed

Replace the label z with \(16+17P\) and examine only the primes 1,621 and 11,503. Both readings repeat after three turns.

| Test | Turn 0 | Turn 1 | Turn 2 |
| --- | --- | --- | --- |
| 1,621 | 920 absent | 5 absent | 696 at row 16 |
| 11,503 | 7,395 at row 2,874 | 1,543 at row 197 | 2,565 absent |

A single row 11,505,874 has residues 16 and 2,874 respectively. We may therefore keep even the row fixed and let the two tests choose different exponents with the same label. Both pass. Their sets of admissible turns are disjoint. If the exponent must be the same, even allowing different rows cannot help. See [one_row, no_shared_exponent and switch_exposed](SameIndex.lean).

## Unresolved

This is a sharp result for a specific observation rule. It gives no unbounded classification of the run counts at which the warning with sixteen swaps allowed requires a new bit. The copy 17 example shows a failure of a weaker witness convention. Only copy 18 is exceptional at the full prefix.
