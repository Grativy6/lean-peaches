# Why the two heights collide

[Try it](index.html) · [Definitions](README.md) · [Paired proofs](MAP.md)

## Offices, cards and the scale

An even chain with 2a−2 drawers has a minimum blank count of a−1. There are exactly **a** ways to attain it. To see the latter, subtract 0 through a−2 in order from the a−1 nonadjacent unmarked positions. The result chooses a−1 positions among a. This correspondence is reversible. An odd chain of length 2a−1 has one cheapest alternating pattern. Thus the number M of smallest cards is the product of the factors a of the even chains, with empty product one. Each factor is at least two.

Only odd chains contribute to the second envelope. To mark the ordinarily absent position 2j−1 in such a chain, take the cheapest configurations on the stretches on either side. They offer j and a+1−j choices. That uses the available extra blank and leaves all other chains at their minimum. The allowance includes this layer because there are at least three odd chains. Hence a factor a of an odd chain contributes the a slips

    M·j·(a+1−j)     for j from 1 through a.

This is the hand argument for the starting equations. The paired results begin with the equations and their previously proved profile laws. A branch that sampled the stack or omits copies need not satisfy them.

## A complete menu from two values

Write H and J for the largest and next-largest distinct counts, with zero as the missing second height. Let D=H−J. Inspect the largest factor among the odd chains.

| Largest factor | H | D | Copies of H per longest block |
| --- | ---: | ---: | ---: |
| 2 | 2M | 2M | 2 |
| 2c−1 with c ≥ 2 | M·c² | M | 1 |
| 2d with d ≥ 2 | M·d(d+1) | 2M | 2 |

For the last two rows, moving one position away from the center of j(a+1−j) loses one or two units respectively. A shorter block cannot enter that gap. The earlier SecondPeak proofs supply those inequalities and counts. Multiplicities are retained even when equal slip values come from unrelated positions.

The table is sufficient as well. Take the specified maximum factor and two further factors equal to two on the odd side. Realize M using one even factor M when M>1 and no even chain when M=1. This constructs an actual eligible row.

It follows that a report has two possible scales exactly when D is positive and even and H/D is a square and a triangular number greater than one. Under a tie, the unequal-frequency answer selects D and the equal-frequency answer selects D/2. A constant packet has only the latter possibility. This is a statement about the number M, with no supplied side information beyond H and J.

## Why the first shared ratio is 36

Let the square-side root be c and the triangular index be d. The equation is

    2c² = d(d+1),   c,d ≥ 2.

For c=2,3,4,5 the doubled squares lie strictly between successive products k(k+1). The lower indices k are 2,3,5,6 respectively. This excludes all four values. Monotonicity then gives d≥8. The pair (6,8) attains equality.

## Equal office sizes

The triangular office contains a longest odd chain with factor 2d, hence length 4d−1. It needs two other odd chains, each at least three drawers long. Any common size must therefore be at least 4d+5.

Set f=d−c+2. The equation implies c≤d and 2d<3c, so 2≤f≤2c−1. Take the following **physical lengths**.

| Office | Chains | Scale |
| --- | --- | ---: |
| Lime | 2, 4c−3, 2f−1, 2f−1 | 2 |
| Plum | 4d−1, 3, 3 | 1 |

Both sizes are 4d+5. The heights are 2c² and 2c²−2. This earns the minimum 37 at (6,8).

## Equal sizes, slip counts and copies of H

The triangular side has at least two top slips. Matching it forces the square side to have at least two longest odd chains. Each has length 4c−3. The square side must spend at least 8c−3 drawers on odd chains even with just three of them. Five odd chains would already cost 8c+3 drawers.

Suppose the total is less than 8c+3. Then there are exactly three odd chains on the square side and fewer than six even-chain drawers. The square scale is twice the triangular scale, hence even. The only possible even lengths on the square side are a single two or two twos. A lone four would give the odd factor three. In these two cases the triangular side has strictly fewer even-chain drawers by the product bound.

The number L of slips is the sum of the odd-chain factors. For b odd chains the number of odd-chain drawers is 2L−b. Equal L means the triangular side cannot have more odd-chain drawers than the square side, which already uses just three chains. This contradicts equal total size.

For equality set q=2c−d. Then 2≤q<2d. Use

| Office | Chains | Scale |
| --- | --- | ---: |
| River | 2, 2, 2, 3, 4c−3, 4c−3 | 8 |
| Hill | 6, 2q−1, 2q−1, 4d−1 | 4 |

The two offices have 8c+3 drawers, 4c slips, the same two heights 8c² and 8c²−8, and two copies of the top value. At (6,8) that is **51** drawers. The bounds are per ratio. The construction is free to choose the gap. It does not assert the same minimum at a fixed pair of raw counts.

## Going higher

The transformation

    c′ = 3c+2d+1
    d′ = 4c+3d+1

preserves the equation and strictly increases both indices. Starting with (6,8) proves the matched office sizes are unbounded. The proof does not require a classification of all solutions by this recurrence.

## Why an exact reading still cannot set stock

Fix any possible scale and the two heights. Keep the largest odd factor and add an even number of factors two, at least two of them. Each added pair of chains contributes six drawers. The maximal factor and even-chain product are unchanged. So the height pair remains fixed as the office grows. This holds for each feasible scale separately.

## What the program sends to a reviewer

For a possible positive scale m, consecutive products m·x(x+p) for p=0 or p=1 are strictly increasing. Two integer inequalities locate the only possible index

    m·x(x+p) ≤ H < m·(x+1)(x+1+p).

If the lower equality fails, no other index can work on that branch. The first branch uses D and p=0. The second uses D/2 and p=1 when D is even. The all-equal case is checked explicitly. For H≤J both branches are disabled. The generated proof checks the applicable inequalities, the candidate tests and exact equality of the proposed menu with all possible offices. Neither theorem requires trusting the search path in Rust.
