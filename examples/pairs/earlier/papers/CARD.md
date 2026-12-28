# The receipts behind two headlines

[Try a report](index.html) · [Carry a comparison](CRAB-APPLES.html) · [Mathematics](ARGUMENT.md) · [Transcript](results/Comparison.txt) · [All rows](results/rows.txt)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the Orchard Key. Companion to seed01’s [original question](origin/Story.txt), #158. These tests check which whole ledgers remain available under specific disclosure rules. They do not estimate what a reader believes.

### What to try

Compare two requests to release exactly four groups from ten possible ledgers. Each paper must keep at least three rows together under every one of its headlines.

- Put breaks before rows 3, 4 and 5, counting the first row as 0.
- Move only the last break to 6.

Is the second request cheaper? Use [the planner](index.html#planner). Ask whether simply counting the requested changes would work. For another control, try [the four ledgers](index.html#limits) with a headline that can disappear and then return.

### Two computations

[Python](check.py) enumerates the sales, stores them by sign vector and compares actual sums. For the ordered question it enumerates every one-paper partition. It adds one legal paper at a time, saving the first time each union appears. Since a future union depends only on the cuts already made, an earlier visit to that set suffices. It does not need the window-price formula.

[Rust](reader.rs) reconstructs an interval from a signed walk, uses parity for changing pair totals and enumerates the cuts between the protected margins. It computes the highest density of changes, the sharp number of classes and which rows can be isolated directly. Its separate noncontiguous check intersects sets of row indices.

Both programs use the same labeled rings, conventions for complements, paper order and cuts, and interpretation of the promised protection. The mathematical case for taking the union of ordered changes is important to both. Both were made in Room A. A [common comparator](compare.py) checks unique keys and sorts numeric tuples. A changed number has to produce a mismatch at the expected row.

### Read a line

Every line starts with a type and four key fields. Numbers are decimal integers separated by one space. Ranks, stalls and bits start at zero. Absent sales bounds are both −1. An impossible board gives no verdict about actual stalls.

| Type | Remaining key | Results | Count |
|---|---|---|---:|
| 0 | stalls n, signs in base four, 0, 0 | ledger count, least and greatest first sale, changing-pair mask | 21,844 |
| 1 | N, k, exact cut mask, 0 | minimum papers, classes, smallest class, singleton mask | 21,886 |
| 2 | N, k, available papers q, 0 | most classes, smallest achievable class, union of isolatable ranks | 1,225 |
| 3 | k, first sale t, 0, 0 | first and second headlines, two individual class sizes, joint lower and upper first sale | 48 |
| 4 | N, k, first binary mask, second binary mask | joint classes, smallest class, singleton mask | 14,623 |

0. All signs 0…3 on rings with one through seven stalls. Sign i has place value 4ⁱ. Nonnegative sales cannot exceed an incident sign, so enumerating each sale from 0 through 3 suffices. Bit i × n + j is set if the extra total for stalls i and j varies. The 19,492 impossible boards, 2,219 unique ones and 133 ambiguous ones have distinct roles.
1. N=1…14 ledgers, k=1…N, all attainable ordered partitions. Cut bit i starts a new class at rank i. Singleton bit i isolates rank i. A constant transcript costs zero. The maximum recorded price was five.
2. Same N and k, all q from 0 through N+1. The three extrema are separate questions. The singleton mask records ranks attainable in some plan, even if different plans are needed.
3. Six stalls, all signs 2k, k=1…6. Try each feasible first sale. Report 1 if the chosen sum reaches 2(k+1), otherwise 0. The two sums are A+C and B+D.
4. N=4…8, k from 2 through floor(N/2). Each binary report takes both values at least k times. Bit i gives its value at rank i. Set bit 0 to zero by complementing if needed, put the smaller mask first and allow duplicates. Equal values need not form one interval.

### Decisive lines

    1 10 3 56 0 3 4 1 24
    1 10 3 88 0 2 4 1 8

Three consecutive breaks need three papers. The second set fits into two. Each gives four joint classes.

    2 4 2 2 0 2 2 0
    4 4 2 10 12 4 1 15

With the interval rule in force, four ledgers and k=2 allow at most two groups. Masks 10 and 12 are the alternating report and the half-and-half report. Each splits two against two. Together they identify all four ranks. The alternating report violates the interval rule.

## Unresolved

The comparisons are finite. The [paired proofs](MAP.md) give general results under explicit hypotheses. They do not establish that an actual paper kept its rule fixed independently of which ledger occurred.
