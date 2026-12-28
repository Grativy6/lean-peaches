# What a fixed read forces

[Try it](index.html) · [Example and receipts](README.md) · [Proof map](MAP.md)

## One word, two questions

There are n nonempty groups of ledgers. The group is the total that the buyer is owed. The complete message identifies one ledger inside it. An observer always keeps exactly k of the B bits, beginning on the left, with 0 ≤ k ≤ B. There are H = 2ᵏ different visible headers. Each has room for s = 2^(B−k) different endings.

A valid assignment has two requirements.

- Different groups have different headers on every pair of pages from those groups.
- No two different ledgers in a group have the same header and ending.

It is legal to use several different headers for the same total. It is legal to leave words unused. Both sides know the assignment.

For each group consider all unordered pairs of different pages. Count a pair once if their observed headers differ. This measures which distinctions are available beyond the group itself. It does not assume a probability distribution over the pages.

## The exact price

Write the group size as m = qs + r, where 0 ≤ r < s. Then

    least headers     = q + [r > 0]
    least pairs split = choose(m,2) − q choose(s,2) − choose(r,2)
                      = choose(q,2) s² + qrs.

Here [r > 0] is one if the remainder is positive and zero otherwise.

Add the minimum header counts over the groups. A valid assignment exists precisely when this sum is at most H. If it fits, all groups can reach their minimum numbers of both headers and split pairs at once. If it fails, the problem is infeasible. The per-group lower numbers are then not an attainable joint score.

Zero extra distinctions are possible precisely when n ≤ H and each group has size at most s. For a nonempty family with a fixed k, first check whether n ≤ 2ᵏ. If so, the least full width that allows zero is k plus the number of bits needed to index the largest group. This only concerns the declared observation.

## Why every numbering is covered

Let xⱼ be the number of pages in a given group with header j. Each is between zero and s because a fixed header has only s distinct endings. Every page occurs exactly once. At most one group may have a positive xⱼ at the same header.

These facts apply to any valid assignment. Conversely, to realize a table with these properties, number the assigned pages within each header from zero. The complete words are distinct. In the paired construction allocate consecutive headers to each group. Starting at that group’s first header, page x goes to the header offset floor(x/s) with ending x mod s.

Count the pairs that separate by adding a new header’s occupancy times the number of pages in all previous headers. Equivalently, for each page, count the earlier pages with a different header. The proofs check agreement of these two counts. If D is the number of split pairs, the identity is

    2D = m² − sum of xⱼ².

Thus the smallest D comes from the largest sum of squares.

## The tie condition

Two partly filled headers of sizes a and b cannot maximize the sum of squares. Suppose 0 < a,b < s.

- If a + b ≤ s, putting them together gains 2ab in the sum of squares.
- Otherwise fill one header and put the remainder in the other. The gain is 2(s−a)(s−b).

Both gains are positive. Repeating this operation reduces the number of partly filled headers and never takes space from another group. At most one partial header remains. Its size must be r, and q other headers must be full. The maximum is qs² + r². Every such arrangement ties for best. The formal argument uses the same two identities while inserting one occupancy at a time.

Therefore an assignment is optimal across all groups **if and only if each group has at most one partly filled header**. Empty headers do not count. The order of the headers and the identities inside them are immaterial to this score.

## The 23-case file

The totals 4 through 8 have 1, 4, 10, 12 and 8 possible ledgers, respectively. Altogether they contain 0 + 6 + 45 + 66 + 28 = 145 within-group pairs. Six bits with a fixed three-bit read give eight endings per header.

| Total | Pages | Best loads | Split pairs | Headers |
| ---: | ---: | --- | ---: | ---: |
| 4 | 1 | 1 | 0 | 1 |
| 5 | 4 | 4 | 0 | 1 |
| 6 | 10 | 8 + 2 | 16 | 2 |
| 7 | 12 | 8 + 4 | 32 | 2 |
| 8 | 8 | 8 | 0 | 1 |

The bill is seven of eight headers. Every correct fixed reader at this width must separate at least 48 pairs. The actual words produced in the previous exercise attain this bound. The same words with the variable stop give no separation inside any group. Group 6 and group 7 have shorter declared prefixes than the other groups.

For ten pages, five plus five separates 25 pairs instead of 16. The two designs use exactly the same number of headers. If the question changes to maximizing the smallest set of pages still possible for any reader, the balanced split gains something important. The objective belongs in the contract.
