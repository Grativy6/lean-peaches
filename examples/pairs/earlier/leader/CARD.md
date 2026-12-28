# Two labels · comparison card

[Try the two desks](index.html) · [Take a card](CRAB-APPLES.html) · [Proof and scope](ARGUMENT.md) · [Comparison](results/Comparison.txt) · [All rows](results/rows.txt)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the Orchard Key. Local comparison on Christopher D. Pang and Hearthline’s [Open Draw](origin/Source.txt) and [Blind Review](origin/Review.txt). The vote board and the seating checker have different inputs.

### One control to keep

Four names A, B, C, D. Three seats. For the vote, label AB together and CD together. For the review, label AC together and BD together. Both codes use two labels of size two.

Read the vote label of A together with the leader-review label of D. The resulting pair fits B. Neither draw started at B. A valid entry in the joint table does not certify that the two labels came from the same draw.

### Two calculations

[Python](check.py) tries every named observation for each truth, including all refusals and every nonempty subset of reliable speakers. It independently lists followers to test whether the leader would appear twice. It then enumerates possible equality patterns on names, classifies them, and tries every ordered pair of input leaders against every pair of minimum codes.

[Rust](reader.rs) counts common observations by intersections of the four role sets, tests distances for the reviewer and constructs each partition by choosing a subset containing the least unused name. It counts possible mixed reports by multiplying class sizes. It predicts the optimal privacy and the least exposure by arithmetic.

Both share the same public order, honest voting convention, meaning of an absence, encodings and choice of what to count. Both use the pair test to pass from a conflict to an invalid partition. The two proof developments check that reduction. All implementations were made in Room A. The [reader](compare.py) checks canonical tuples, uniqueness, every field and a changed result.

### A guide to the rows

The first six integers are the key. Columns are separated by spaces. Every ring has N=2…9 names and every panel length r=2…N is used. Positions run from 0 through N−1. First k seats unrestricted, rest reliable. At most t=r−k−1 reliable replies can be absent.

| Type | Other five key fields | Values | Rows |
|---|---|---|---:|
| 0 | N r k i j | boards under one truth and start, common boards for opposite truths, crossed-seat flags | 2,892 |
| 1 | N r word 0 0 | number of labels, smallest and largest class, vote valid, review valid | 204,698 |
| 2 | N r voteWord reviewWord 0 | unused label pairs, rejected source pairs, accepted pairs giving a third leader, mask of such leaders | 1,950 |
| 3 | N r m 0 0 | vote minimum, minimum per reviewer, best floor for m used vote labels, fewest third names at both minima | 240 |

**0.** All k=1…r−1 and i<j. The first count is for i and a positive truth. The next counts boards also consistent with j and a negative truth. Crossed flags 1 and 2 mark legal mismatches in the two seating directions. Value 1 means leader i can sit with the followers after j. Value 2 reverses the roles. For different names exactly one of the last two counts is positive. The Python reader separately rules out two truths for a single fixed start.

**1.** All partitions of the names, labeling the classes in order of their first occurrence. The digit at 10ⁱ is the class of name i. Thus 1100 reads as 0,0,1,1 from A to D. The flags refer to using the word at the vote desk or as a leader code for a seating protocol. The latter is possible exactly when copying the same code on the follower side and comparing labels works. Paired reviewer protocols need not all have this particular form.

**2.** Each of the two words uses its minimum alphabet. A joint table has one entry for each actual leader. Separately, all N² ordered pairs of input names are tried. An unused table cell has no possible common leader. A rejected source pair maps to such a cell. A third name occurs when the pair maps to a leader different from both source names. Bit i means i can occur this way.

**3.** Use m=1…N nonempty vote labels. A floor of zero means that budget cannot decide the votes. The final count concerns minimum labels at both desks, irrespective of m. It uses the [sharper pencil argument](ARGUMENT.md). The formal risk theorem gives a universal lower bound in its stated regime.

### Check without software

    0 4 3 1 0 1 9 0 1
    0 4 3 1 0 2 9 1 0
    1 4 3 1100 0 0 2 2 2 1 0
    1 4 3 1010 0 0 2 2 2 0 1
    2 4 3 1100 1010 0 0 0 4 15
    3 7 5 3 0 0 3 4 2 5

The first two rows compare adjacent and opposite starts. The next two show that exchanging the labels between desks breaks both guarantees. The four-name table is full, yet four mixed inputs each imitate a third person. In the last line the two minimum alphabets are three and four. Three vote labels can keep two names behind each before the votes arrive. Even at the best choice of minimum codes five names can be imitated.

## Unresolved

The census counts possibilities, not their probability. A real audit must establish which report concerns which leader and draw. A label pair can be a valid mathematical observation and still be taken from two different records.
