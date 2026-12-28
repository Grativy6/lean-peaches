# Where the extra flags can go

[Exercise](index.html) · [Problem](README.md) · [Proof map](MAP.md)

Two reviewers join a panel. Every old answer stays fixed, the cases are exactly the same and each new reviewer casts either zero or one flag per case. The data are histograms. We ask about the **count ledger** of how many cases in each original group gained zero, one or two flags. We deliberately do not subdivide a single flag by the name of its reviewer.

## Start with two cases

| Case | Old count | New count in ledger A | New count in ledger B |
| --- | ---: | ---: | ---: |
| First | 0 | 1 | 2 |
| Second | 1 | 2 | 1 |

Ledger A gains two singles. Ledger B gains a double and a stay. Both reports are identical across the two explanations. A single case cannot do this, because the old and new count then specify its gain.

## Test whether any ledger fits

Let n be the number of old groups. Their indices are 0 to n−1. Write aᵢ and bᵢ for old and new masses, with zero beyond the end. Write Aᵢ and Bᵢ for cumulative sums **through** group i, taking negative indices as zero. The new report runs to n+1.

Both reports must have the same total. Also, at every cut,

    Aᵢ₋₂ ≤ Bᵢ ≤ Aᵢ.

No case can travel left, and every case starting at least two places below the cut has to finish below or on it. These tests suffice. One construction lines up the old and new counts in increasing order and pairs equal ranks. The two inequalities say that the second count of any pair is at least the first and at most two above it. The proofs also build the ledger directly from the cuts.

## The least overlap is simultaneous

Let dᵢ count cases gaining two flags from group i, sᵢ cases staying there, and tᵢ cases gaining one flag. Set d₋₁ = 0. Counts crossing a cut satisfy

    Aᵢ − Bᵢ = tᵢ + dᵢ + dᵢ₋₁.
    sᵢ = Bᵢ + dᵢ₋₁ − Aᵢ₋₁.

Subtract the first equality at adjacent cuts to recover the new rows, or read the columns directly as bᵢ = sᵢ + tᵢ₋₁ + dᵢ₋₂. These equalities also show why the double counts specify all remaining cells.

Define

    Lᵢ = max(0, Aᵢ − Bᵢ₊₁)
    Rᵢ = Aᵢ − Bᵢ − Lᵢ₋₁ − Lᵢ.

The stay equation at i+1 forces dᵢ ≥ Lᵢ. Every lower bound is attainable simultaneously. Set dᵢ = Lᵢ, tᵢ = Rᵢ, and compute sᵢ using the displayed stay equation. The stays are nonnegative by definition. Either lower bound in Rᵢ is at most Aᵢ − Bᵢ. When both are positive their sum is at most that difference because Aᵢ₋₁ ≤ Bᵢ₊₁. Thus every Rᵢ is nonnegative. The right boundary closes by equal total mass.

## Every alternative comes from neighboring trades

For each pair i and i+1, choose an integer zᵢ ≥ 0. Each unit replaces one single from each group with a double in group i and a stay in group i+1. Then

    dᵢ = Lᵢ + zᵢ
    tᵢ = Rᵢ − zᵢ₋₁ − zᵢ
    sᵢ = (baseline stays in group i) + zᵢ₋₁.

With zero trades outside the path, exactly one kind of constraint remains.

    zᵢ₋₁ + zᵢ ≤ Rᵢ.

The displayed equations show sufficiency and necessity. Conversely any ledger determines zᵢ = dᵢ − Lᵢ, so this description loses no count ledger. For a single group, the largest possible dᵢ is Lᵢ + min(Rᵢ, Rᵢ₊₁) with Rₙ = 0. The individual maxima can compete for the same singles.

## A lower witness and an upper receipt

Walk left to right. At each edge take the smaller of the remaining singles on its left and all the singles on its right. Let Gᵢ be the resulting number of trades inside groups 0 through i. Then G₀ = 0 and, writing G₋₁ = 0,

    Gᵢ = min(Gᵢ₋₁ + Rᵢ, Gᵢ₋₂ + Rᵢ₋₁)     for i ≥ 1.

This follows by subtracting the trades at the preceding edge from the left capacity. Now mark groups so that every neighboring pair touches a marked group. Charge Rᵢ for marking group i. Every trade consumes at least one charged single, so any such selection bounds every ledger. A free group can always be marked.

The minimum charge satisfies exactly the same recurrence. If i is marked, pay Rᵢ plus the optimum through i−1. If i is skipped, mark i−1 instead and pay its charge plus the optimum through i−2. Both options can be constructed. Hence the greedy trade count and the least cover charge coincide. In graph language this is a path with integer vertex capacities and a minimum weighted vertex cover.

The minimum double count is the sum of L. The maximum adds the greedy trade count. Stop the scan after any desired number of trades to get **every integer in between**. An upper receipt needs only a feasible trade list and a cover whose charge matches its length counted with multiplicity.

## Three ways to say there is only one ledger

For compatible reports the following statements are equivalent.

1. Every neighboring pair has at least one group with zero available singles.
2. Only one total number of double flags is possible.
3. Exactly one count ledger is possible.

If a pair of positive neighboring groups exists, one trade changes the total by one. If none exists, no transfer can occur and all cells are forced. This is different from a clerk choosing to disclose a total that the reports alone did not force.

## Back to The Missing Dust

A zero-overlap ledger can be read as a single new witness who flags a case whenever either reviewer did. Conversely, give all flags from any one-witness explanation to one of the new reviewers and leave the other silent. The two-reviewer report has one extra slot at the top. It must be empty. [CarryLaw](link/Carry.terms) proves the equivalence using the original one-witness definition from basket 51 in both languages.

In the formal files, `Old n a i` uses a prefix **excluding** i, and `f (i+1)` is dᵢ. The graph has a final vertex of capacity zero. Those shifts avoid negative indices. The case n = 0 in the formal statement allows no original cases. For a real panel with no old reviewers use **one** old bin, containing every case at zero.
