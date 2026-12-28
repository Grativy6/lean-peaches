# The five faces at 42

[Compare the two branches](index.html) · [Small experiment](faces.py) · [Results](results/Faces.txt)

Use the eight histories for the bill of 42. Give each of the seven lines a vertex. Join two vertices if **every** answer pair has the same number of compatible histories. All four patterns are possible everywhere. A link requires the stronger count of two witnesses in each cell.

| Component | Vertices | Edges | Three-vertex faces |
| --- | --- | ---: | --- |
| Tetrahedron | 1, 2, 4, 7 | Every pair within this set | 124, 127, 147, 247 |
| Triangle | 3, 5, 6 | Every pair within this set | 356 |

Here 124 means the set of base rates one, two and four. The figure describes a graph. No coordinates or equal Euclidean lengths have been supplied.

**The five faces are exactly the triples whose three answers determine the entire history.** Every other triple permits only six distinct observed patterns across the eight histories.

## A possible explanation

Complement every bit. At 42 this preserves the total because the two complementary invoices add to 84. The histories therefore arrive in four opposite pairs. Choose one history from each pair and write the four answers to a named line as a column. Flip that whole column if its first entry is one. Only three free bits remain.

Every pair of the seven questions has all four patterns, so no normalized column is repeated. There are eight possible columns. Seven are in use. The four selected representatives in this experiment and the normalization convention are given in the [script](faces.py).

Two distinct normalized columns produce equal counts precisely when they differ in two places. Since the first bit is fixed, this happens precisely within the same parity class. One parity class contains four columns and the other three. This gives the two complete components above.

A triple of questions attaining all eight possible patterns must have a balanced pair table for each of its three pairs. For the converse, complementation matches opposite patterns. If the pair tables are all balanced, it forces every triple cell to occur once. One way to see this is to count the opposite pairs of three-bit words, using one representative beginning in zero. The other two bits have to realize each pair once.

## The missing column

Take the three lines on the smaller component and add their reply bits modulo two. This supplies one extra, completely determined question. On the four normalized representatives, the parity of the three columns from that class is the omitted column, since the four possible columns of a given parity sum to zero bit by bit.

| Distance in differing answers | Original seven | With derived eighth answer |
| ---: | ---: | ---: |
| 3 | 12 pairs | 0 |
| 4 | 12 pairs | 24 pairs |
| 7 | 4 pairs | 0 |
| 8 | 0 | 4 pairs |

A new check can change every distance of three without creating another independent observation.

The paired proof in this kit checks the one- and two-line criteria and the stated exposure cases. This geometry is a **hand argument and bounded computation**. The script reads two separately checked inputs for the same invoice, compares their histories with direct enumeration, and tests each of eight choices of the omitted column. They share one source model.

Can we prove the geometry in both languages for every eight-row table closed under complementation, with all four patterns on every pair of seven labeled questions? Is the eighth complementary question unique up to exchanging its two answer labels?
