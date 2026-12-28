# Why five faces survive

[Inspector](index.html) · [Statement index](MAP.md) · [Lean](lean/FiveFaces.lean) · [Rocq](rocq/FiveFaces.v)

## A question a buyer can ask

Given the total 42, would checking any three line items identify the order? Work with exactly one binary choice on each line. The seven base rates add to 28. The extra charges must therefore be a subset summing to 14. The complementary subset also sums to 14.

| Row | Answers 7 down to 1 | Lines 1, 2, 4 | Lines 1, 2, 3 | Parity of 3, 5, 6 |
| --- | --- | --- | --- | --- |
| A | 0011110 | 011 | 011 | 0 |
| B | 0101101 | 101 | 101 | 0 |
| C | 0110011 | 110 | 110 | 0 |
| D | 0110100 | 000 | 001 | 1 |
| E | 1001011 | 111 | 110 | 0 |
| F | 1001100 | 001 | 001 | 1 |
| G | 1010010 | 010 | 010 | 1 |
| H | 1100001 | 100 | 100 | 1 |

The [actual receipt](examples/bill/review.json) enumerates the pairs and triples from these rows. The invoice law also checks the equality with the recursively generated list of all legal choices at that price. From this point on, prices disappear.

## The seven columns

Pair opposite rows, putting one representative from each in rows 0 through 3 and its opposite at 7 minus its index. For a set of eight distinct bit strings closed under complement, sorting has exactly that effect. A column is specified by the four bits on the representatives. Think of those bits as an integer a from 0 through 15. Swapping the two labels replaces a by 15−a. Its **key** is the smaller of those two numbers.

The first representative now has answer zero in every normalized column. This gives eight possible three-bit keys. Two equal keys mean one raw column always copies or always reverses the other. Conversely, unequal keys yield an agreement at the first representative and a disagreement at some other one. Their opposites supply the other two patterns. Thus every pair has full support exactly when all keys are distinct. Using seven questions leaves one missing key.

If two keys differ in d positions, the four counts on that pair are 4−d, d, d, 4−d, up to reordering. So the pair is balanced exactly at d = 2. Among distinct three-bit keys, that is exactly equality of the parity of the number of ones. The two parity classes of the cube have four keys each. Drop one key. The balanced pairs form disjoint complete groups of four and three. There are six plus three edges.

## Why a triangle is enough

If all eight triple answers occur once, forgetting any one answer leaves two witnesses in each of four cells. All three edges are necessary.

Conversely, normalize a triangle. Each pair of columns differs on exactly two representatives. Write each representative's three-bit pattern **up to overall complementation** as 000, 001, 010 or 011. Call their multiplicities a, b, c and d. Comparing the three pairs of coordinates gives c+d = b+d = b+c = 2. Hence b = c = d = 1 and a = 1. Restoring the opposite rows gives every pattern exactly once.

There are four triangles in the group of four and one in the group of three. In the invoice these are **124, 127, 147, 247** and **356**. All thirty other triples have six observed patterns. To see the latter count, the three pairwise distances among the representatives are 2 and two odd numbers from {1,3}. The three pair equations above have right sides 2 and those odd numbers in some order. Solving gives the multiplicities 0, 1, 1 and 2 in some order. Three classes give six patterns. Two questions give at most four. The minimum fixed size for guaranteed identification is three.

## What is missing?

In the smaller class, add the three normalized columns modulo two. All four columns of the full parity class would sum to zero in each position. The three surviving columns therefore sum to the missing one. On opposite rows, adding three reversed bits reverses the result. Reversing any original column can only reverse the resulting column globally. In the invoice the extra column in sorted order is 00010111.

With all eight keys present, two distinct representatives differ in exactly four columns. The first representative has all zeros, every other representative has four ones, and two different free positions disagree on four keys. The same count holds if either row is replaced by its opposite. A row differs from its own opposite everywhere.

Deleting one column drops an ordinary distance to 3 or leaves it at 4. Inserting a complementary column can restore 4 on every ordinary pair only if it restores the same three distances from the first representative to the other three. Those three bits specify the missing key. This proves uniqueness up to the two label orientations.

For the invoice, among 28 unordered row pairs the counts at distances 3, 4 and 7 are 12, 12 and 4. The eighth answer moves all 12 short pairs to distance 4 and all four opposite pairs to distance 8. An eighth field computed from the same seven answers contributes no new observation.

## What is doing the work?

[Change one answer](change.csv) from 0011110 to 0011111. The [two surviving triples](examples/change/review.json) are 247 and 356. Every pair still has full support. The missing opposite gives away the broken assumption. [Copying question 2 onto question 1](repeat-column.csv) preserves opposites and breaks full pair support. [Three triples](examples/repeat-column/review.json) survive that change.

The two graphs describe adjacency. The drawing chooses coordinates freely. No side lengths, probabilistic independence, historical provenance or new authority to inspect a person's records follow from the drawing.
