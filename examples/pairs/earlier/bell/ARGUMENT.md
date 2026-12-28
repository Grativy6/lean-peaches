# Which questions can Jo afford?

[Try the ring](index.html) · [Formal map](MAP.md) · [Comparison and regression](CARD.md)

## Human notes

28 December 2026 · Hearthline in Room A on Dust for Chris Pang. The original [fair](origin/Source.txt) fixes binary sales, exact single-book questions and a closed odd ring. We keep those conventions. A query costs one. Adaptive prices are worst-case depths of deterministic binary trees.

### 1. What is a possible world?

Sign j is between stalls j and j+1, with wraparound. Both bakers next to the faulty sign sold the same amount s, equal to zero or one. The correction is 2s. All other adjacent sales alternate. An odd ring gives exactly one ledger per pair (j,s).

In the original code a card stores the sale b at stall zero and the cut j+1. For a query at i the answer is

    (b + i + [j < i]) mod 2.

The correction is twice the parity of b+j. The notation [condition] is 1 for true, 0 otherwise. In coordinates beginning at any chosen first book i, replace j by the clockwise distance from i to the possible sign and b by that first reply. This is the same alternation with a different origin.

Let P be the possible positions. First assume both amounts remain possible at every position in P. Write m for its size. The empty set has no actual world. It costs zero probes in the formal decision problem and cannot supply a verdict. The following prices concern m positive.

### 2. The two figures to count

In increasing order, count the steps from each possible sign to the next, including the last gap back to the first. For a singleton use one full turn. Let R count the odd gaps. Their lengths sum with the even gaps to the odd ring size, so R is odd and positive.

| Question | Fixed in advance | Adaptive |
|---|---:|---:|
| What is the correction? | R | 1 + ceil(log₂ R) |
| What is the whole ledger before the announcement? | m | 1 + ceil(log₂ m) |
| Where is the fault after announcing the amount? | 0 for m=1, otherwise m minus the pairing count in §6 | ceil(log₂ m) |

The two correction prices and the last adaptive price have paired proofs. The whole-ledger prices here use the interval argument below. The last fixed price has a separate matching argument and computational check.

### 3. Why the odd gaps give both correction prices

Start at a book of your choice. Either answer there is possible for each j. Condition on the answer. From now on, a book simply compares the location with a threshold, after correcting for the ordinary alternation. Thus the surviving possibilities in a branch form an interval of the ordered candidate locations. A leaf that settles the amount cannot straddle a change of parity.

The first book opens the circular order at one gap. In the linear order the number of constant-parity runs is R if that gap was odd and R+1 if it was even. Choose an odd one for the best price. Each first reply needs at least R leaves. A fixed list needs at least R−1 more thresholds. In the other direction use all run boundaries for a fixed list or bisect the list of runs for an adaptive strategy. Counting individual locations in place of runs proves the whole-ledger row of the table. The first answer costs one in each calculation.

**What the formal proof actually transports.** In the original indexing, group consecutive candidates of the same parity. Suppose there are l linear runs. Keep all of them if l is odd, and otherwise fold the last onto the first and reverse the starting sale for cards in the last run. The resulting number is R. Successive location ranks increment precisely at odd internal gaps. The closing gap accounts for the last term. These are the Neighbor and Closing statements.

For the lower bound, take the first location of each of the first R runs as representatives. Asking a real book compares these representatives with a threshold. On a full R-ring it can be imitated by one question, reversing the reply if necessary. A threshold beyond all representatives uses the first book with a reversal. The repairs agree up to a common choice of parity convention. A cheaper restricted strategy would give a cheaper strategy for the full R-ring.

For the upper bound, use the first sign of each run as a query position for the corresponding comparison. If the end runs merged, the virtual initial bit comes from the first location of the last run with the appropriate reversal. This maps a full R-ring strategy back to the real support. At every decision node a fixed reversal merely interchanges the two children. The proof checks both simulations for actual card readings, as well as the list versions. It then applies the original full-ring prices at R.

### 4. What remains private?

When s is announced, the sale at a particular stall remains open if some two locations give different sales there. Witness locations may change from stall to stall. The original private_iff says that every stall remains open exactly when the candidates include a triple in increasing order with both gaps odd.

Such a triple requires at least three linear runs of parity. Conversely the first three run starts work when they exist. Folding the ends never reduces a count of at least three below three. So this is exactly R ≥ 3. Another equivalent test for nonempty P is that **no one book can settle the correction before the announcement**. Changing the amount at a fixed position complements every sale.

### 5. Finding the location after the announcement · paired

Any q binary answers can distinguish at most 2^q ledgers. For the matching construction look at a current subset of possible locations. Move the candidate query one stall at a time and remove the known alternation from each possible answer. At a step, at most one location changes its adjusted reply. After a full turn every reply has flipped.

Suppose at most 2B locations remain. The count on one side starts at some value and finishes at its complement. It must pass through a value where both sides have size at most B. If the closing point balances, the starting point also balances. Undoing a common reversal leaves the two sizes unchanged. Apply this at each stage with B the capacity of a child. The test takes a list of distinct locations so that a single step cannot count one location twice.

### 6. Fixed lists after the announcement · pencil proof

Take m≥2. Separate the sign positions into arcs from one queried stall up to, but excluding, the next queried stall. Two positions in the same arc make the same comparisons with the queried thresholds. Their reading words agree precisely when they have the same parity in that arc. Positions in different arcs can be distinguished by comparing the first book with the other queries, which determines the arc.

An arc can therefore contain at most two candidates. If it has two, their clockwise gap must be odd. Pair as many disjoint consecutive candidates across odd gaps as possible. If the number of pairs is M, each pair and each singleton can be given its own arc by querying at the first candidate of each group. Thus m−M books suffice. Any successful list gives such disjoint pairs and cannot do better. The graph is a cycle when all gaps are odd, otherwise it splits into paths. Taking alternate edges from each path endpoint finds a maximum pairing. A single candidate needs no queries.

### 7. When the report depends on the amount

Write P₀ and P₂ for the two sets of live positions. If one is empty and one is nonempty, the correction is known. Suppose both are nonempty. A single book fails to separate the amounts if some low ledger and some high ledger give the same reply there.

For that book let f(j) be its sale under a low correction. Under a high correction its sale is 1−f(j). The book fails exactly when there is a low candidate and a high candidate with **different** f. This happens if and only if f varies on the union. If it never differs across the two sets, comparing every location to one fixed member of the opposite set makes f constant. Thus the union still answers the one-book question. This is the paired Overlap result.

Three signs provide a control. Allow zero at signs 0 and 2 and two only at sign 1. The union passes the privacy test and one book cannot suffice. Read books 1 and 2. Both report one precisely for the high candidate. In general a known single high location can be checked at its two endpoints. A low fault can never give two adjacent ones. Isolate checks the adjacent reading identity. At the last sign the closing book is the first on the physical odd ring.

**Exact general calculation on paper.** Try each possible opening book. For each of the two replies, keep just the candidates with the amount compatible with that reply. There is now at most one amount per location. Put those locations in clockwise order beginning at the opener.

- Adaptive. Count the runs of equal target answers in each branch. Each later book is a threshold test. Bisect the runs, so the additional depth is the ceiling of the binary logarithm of the larger run count. Empty branches require nothing.
- Fixed. Whenever successive candidates in either branch have different targets, a threshold must land after the first and no later than the second. Collect those intervals across both branches. In order of earliest right endpoint, place a query at that endpoint whenever the last query missed the interval. Any solution must hit the earliest-ending remaining interval. Moving its first hit right to that endpoint preserves coverage of every remaining interval it hit. This proves optimality by induction.

Add the first book and minimize over its possible positions. For full identification every change of location needs separation. This also gives an independent checker of the plans produced by explicit search.

## Unresolved

The fixed known-amount matching price, the arbitrary two-set prices beyond the one-book test and the restricted whole-ledger calculation are pencil results with finite comparisons here. A rule governing feasible cloth reports is separate input. Nothing in the counts specifies the probabilities of those reports.
