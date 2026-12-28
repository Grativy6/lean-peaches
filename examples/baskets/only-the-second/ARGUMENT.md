# Reading the other envelope

[Stockroom](index.html) · [Purpose](README.md) · [Proof inventory](MAP.md)

## What is lost

A factor a ≥ 2 denotes an even chain of length 2a−2 or an odd one of length 2a−1. The manual is the multiset of lengths. The scale M is the number of smallest cards.

On an even chain the unmarked positions of a smallest card are a−1 nonadjacent positions chosen from 2a−2. Subtract 0,1,…,a−2 successively from the positions. The result is a choice of a−1 places among a, hence a possibilities. An odd chain has one alternating minimum. Choices multiply across chains, so M is the product of all **even-chain factors**, with empty product one.

In an odd chain, position 2j−1 never occurs on a smallest card. Include it now. The remaining stretches have even lengths 2j−2 and 2(a−j). The chosen position and their two cheapest covers use precisely one extra blank. There are j and a+1−j ways to cover those two stretches. The remaining chains can only use their minimum choices. Having at least three odd chains ensures the complete next layer still fits the allowance. This gives one B slip for every j from 1 to a.

    Value = M · j · (a+1−j)

This is the hand derivation. The paired proofs start with these lists, called Strip in the pinned BlindTables material. Concatenating the strips for the odd chains gives Sheet. The order of the submitted slips is arbitrary.

## Read the two heights

Write the largest odd-chain factor as 2c−1+p, with p either zero or one. For each strip of maximal length, the two central positions c and c+p coincide when p=0. Positions w steps farther from the center have height

    M · (c(c+p) − w(w+p)).

For c ≥ 2 the maximum H is M·c(c+p). The next distinct height J is lower by M·(1+p). Each strip of maximal length contributes 1+p copies of H and two copies of J. Strictly shorter strips cannot enter the gap. The only way a shorter one reaches J is when c=2, p=1 and the shorter factor is three.

| Largest factor | Gap D | Count at J relative to H | H/D |
| --- | ---: | --- | --- |
| 2 only | 2M | J is absent, recorded as zero | 1 |
| 2c−1, c ≥ 2 | M | Twice as many | c² ≥ 4 |
| 4 | 2M | Same number or more | 3 |
| 2c, c ≥ 3 | 2M | Same number | c(c+1)/2 ≥ 6 |

A shorter factor three contributes the middle slip 4M. The factor four contributes two 4M and two 6M. Equal multiplicities alone would misread a packet with both factors. Inspect the **Overlapping counts** example. The guard H ≤ 3D also handles the all-equal case. Combining the four rows gives the bit rule and proves that D is M or 2M.

A concrete pair of complete offices, each with 53 drawers and 28 slips, proves necessity in the worst case. Copper has lengths 2, 3, 3, 3, 21, 21. Olive has 11, 11, 31. Both return H=72 twice and J=70. The next value occurs four times for Copper and twice for Olive. M is two or one respectively. Any rule reading only H and J would have to give two different answers to the same input.

## Read the grid as a second check

Let g be the greatest common divisor of all the numbers in B. Every number is a multiple of M and g divides H−J. This also holds for J=0. Thus g=M or 2M.

- If g=M and the largest factor is odd, H−g is the second height with twice the multiplicity. For an even largest factor, H−g is strictly in the empty gap. A constant packet would have g=2M.
- If g=2M, a constant packet has H=g. Otherwise H−g=J and the frequencies match. The exceptional extra contribution would require a factor three and a number 3M, which cannot be divisible by 2M.

So use g/2 when H=g or H and H−g have equal multiplicity. Otherwise use g. The grid reading considers exactly one divisor step, even if no slip has that number. Both readings use the same packet. Agreement does not authenticate it.

## Recover the odd chains and test the whole packet

The least value of one block is Ma, since j(a+1−j)−a = (j−1)(a−j) ≥ 0. The least remaining count determines a shortest factor. Remove one copy of the entire pattern, then repeat without changing M. The earlier reconstruction proof treats multiplicities as part of the observation.

Confirm checks positivity, the full eligibility rules and the regenerated bag. An explanation exists exactly when the check succeeds. In that case an office is compatible exactly when its odd factors match those recovered, its even factors multiply to M and its lengths meet the office rules. In particular any positive M can be realized by one even factor M when M ≥ 2, or by no even chains when M=1.

## Why the quote is sharp

Let O be the number of drawers on odd chains, fixed by the recovered odd factors. Two even factors a and b contribute 2(a−1)+2(b−1) drawers. Replacing them by the single factor ab preserves the product. The drawer count grows by

    2(a−1)(b−1) > 0.

Repeated merging gives the largest compatible office. Its size is O+2(M−1). Equality holds exactly when there is at most one even chain. For any submitted stock N, coverage for every compatible office is equivalent to N ≥ O+2(M−1). This claim assumes a compatible office exists. On invalid mail the reader refuses the request.

## Uniform rescaling

Multiplying each B slip by an integer k ≥ 1 commutes with generating the strips at scale kM. The original odd factors still work. Use one even factor kM when it exceeds one. This constructs an eligible branch. The reader must return the new scale kM. The first envelope of the original delivery, however, fixes M independently of B. Matching it to the rescaled B would give M=kM with M positive, so no k>1 can pass the two-envelope test.
