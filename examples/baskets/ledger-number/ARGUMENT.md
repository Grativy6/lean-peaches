# Counting the tables behind the reports

[Exercise](index.html) · [Use a saved ledger](README.md) · [Proof files](MAP.md)

## What a ledger counts

The before and after reports list case counts by number of flags. Take the same cases and old flags throughout. Add two binary reviews. For each old group, the ledger records three numbers, the counts gaining zero, one and two flags. Exchanging names inside any cell does not create a new count ledger.

For old group i let Aᵢ and Bᵢ be the respective cumulative counts through i. Assume both reports have the same total, and Aᵢ₋₂ ≤ Bᵢ ≤ Aᵢ everywhere. Negative prefixes are zero. These are the exact conditions for compatible counts, proved in [TwoMore](lean/pinned/TwoMore.lean).

At least Lᵢ = max(0, Aᵢ − Bᵢ₊₁) cases in each old group i gained both flags. These lower bounds can all hold together. That baseline has Rᵢ = Aᵢ − Bᵢ − Lᵢ − Lᵢ₋₁ cases gaining one flag in group i. Let L and M denote the sums of Lᵢ and Rᵢ respectively.

An exchange at i takes one available single from i and one from i+1. It leaves a double in i and a stay in i+1. Let zᵢ count these exchanges. The legal schedules satisfy

    zᵢ ≥ 0
    zᵢ₋₁ + zᵢ ≤ Rᵢ

with zero entries outside the path. The last group has no right neighbor, so we record a final zero in the schedule. Once z is given, the double count in each group is Lᵢ+zᵢ. Its singles are Rᵢ−zᵢ₋₁−zᵢ. Subtract both from the group size to get the stays. Conversely any ledger forces zᵢ by subtracting Lᵢ from its doubles. This is why we can count schedules in place of ledgers. The overall overlap is L plus the number of trades.

## Catalog construction

Let R be the list of group capacities. At the first boundary there are two disjoint possibilities.

1. **No exchange on that boundary.** Put a zero at the start of the schedule, discard the first group and solve the tail.
2. **At least one exchange.** Spend one single at each end. Keep both groups and solve the reduced problem. Add one to the first entry of the returned schedule.

The second branch is available only when both ends have a single. If exactly j trades are wanted it also requires j > 0 and leaves j−1. Each step reduces either the total capacity or the list length, so M plus the list length suffices as a recursion budget. This process lists all legal schedules in increasing lexicographic order. The first differing boundary distinguishes two branches. In particular, a pair of groups with two singles each admits 0, 1 or 2 exchanges. Deleting the boundary after using it once would miss one ledger.

The formal mode parameter q uses zero for every schedule and j+1 for exactly j trades. The file interface asks for the actual double count and computes j by subtracting the forced minimum. A requested count below that minimum is excluded before subtraction.

## The largest catalog

Write f(M) = F(M+1), where F(0)=0 and F(1)=1. The empty profile and a single available unit each allow one schedule. Ignore leading groups of capacity zero. The no-exchange branch on the first positive group discards at least one available unit. The exchange branch uses exactly two. For M ≥ 2 the induction therefore gives

    number of schedules ≤ f(M−1) + f(M−2) = f(M).

If all M available singles are consecutive and in different groups, the branches leave exactly M−1 and M−2 consecutive singles. Both bounds are attained. Every such profile is realizable by synthetic reports. Take one old group per capacity, set the old row to the capacities and move each case one column right. The new row is the same list with a zero at each end. The formal realization also covers the vacuous zero-length list, for which both reports have zero mass.

For equality when M ≥ 2, the exchange branch must exist. Otherwise the no-exchange branch has at most f(M−1) < f(M). The first positive group must have exactly one single. Discarding two or more would fall strictly short of the first branch's bound because f strictly increases after its first two equal values. The tail must itself be tight and start with a positive group. Induction forces one block of ones, allowing empty groups only at the ends. M=0 and M=1 satisfy the same description.

## Fixing the total

For exactly j exchanges, consider the bound C(M,j)=choose(M−j,j), interpreted as zero for 2j > M. The two branches give the recurrence

    C(M−1,j) + C(M−2,j−1)
      = choose(M−1−j,j) + choose(M−1−j,j−1)
      = choose(M−j,j).

At j=0 only the first branch remains. At M=0 or 1 no positive j fits. For a consecutive run of ones, every schedule is a tiling by unpaired singles and j disjoint neighboring pairs. Contract each pair to a single tile. Choose which j among the M−j tiles were pairs. This gives all schedules exactly once.

For the broad ceiling every equality case is characterized. For an individual j the proof gives a sharp upper bound and a family attaining it. Other arrangements may tie for that j.

## What one number costs

If the agreed catalog has c positive entries, its zero-based indices are 0 through c−1. With b fixed bits there are 2^b labels. Distinct ledgers require distinct labels, and indexing realizes them whenever c ≤ 2^b. The minimum is the length in bits of c−1, taking length zero for zero. The exact label comparison theorem is inherited from [RunNames](lean/pinned/RunNames.lean). The proofs supply existence, distinctness and recovery of the listed pages, plus the equality between the finite schedule model and the count problem.

When c=0 there is no valid index. In the logic an injective labeling of the empty set exists even with no bits. The reader explicitly distinguishes an impossible total from a unique ledger.

For the 23-case example the five groups have R = (4,2,3,2,4). The polynomial by trade count is

    1 + 4x + 10x² + 12x³ + 8x⁴.

The coefficient of x² is 10. To get six double flags, four forced doubles leave two trades. One schedule is (2,0,0,0,0). It has full index 29 and conditional index 9. The individual checks reconstruct the schedule and both histograms from those numbers.

Page identity is conditional on the reports, numbering convention and any shared total. A position alone does not establish authorship, provenance or the historical truth of a proposed ledger.
