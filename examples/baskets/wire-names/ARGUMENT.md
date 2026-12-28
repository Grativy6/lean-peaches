# Three ways to lose a name

[Lab](index.html) · [Proof files](MAP.md) · [Example plans](plans.json)

## From a sunflower to a circuit

Each of the [52 B94 winners](../fifty-two/examples/evidence.json) is a five-element selection of X1 through X11. The four y labels were common to every design. Reuse only the x selections as test patterns. The first row in the file is 1547, which lights X1, X2, X4, X10 and X11. The low bit is X1. The new theorem concerns the incidence table. The earlier real geometry supplies a reason for that particular table to exist.

A column is the history of one pin across all tests. Bit zero corresponds to the first test. Keep the receiver’s channels A through K distinct throughout. A zero column still belongs to a known channel.

## Named tests

A pin’s signature is its binary column. If two signatures coincide, trading those wires changes no observation. If all differ, match each received column to its unique source. With three tests, at most eight names can be told apart. Four suffice. The first exhibit uses masks 1547, 659, 1315 and 789. Its columns in X1–X11 order are

~~~text
15   7   8   1   10   4   0   2   12   11   5
~~~

[FindPins](lean/FindPins.lean) checks this construction. [NoSilent](rocq/NoSilent.v) has a four-row choice using every pin.

## Unnamed rows

Now the rows could have been permuted. With distinct signatures, a different alignment is dangerous precisely when permuting row positions preserves the set of columns and moves a column to another one. Such a move supplies an alternative naming. Conversely two different wirings consistent with the same anonymous rows would, by undoing one alignment and applying the other, give just such a move. The formal predicate [Rigid](lean/WireFrame.lean) states this test for every row permutation. The correspondence with a physical observation is the interpretation of that test.

For four tests, form the sixteen possible columns and keep eleven different ones. Exactly **64** sets have five ones in each row. For every such set, a transposition or two simultaneous disjoint swaps preserve all eleven columns as a set and move at least one. This finite obstruction applies to any four weight-five rows. No sunflower restriction enters that lower bound.

Five suffice. Take masks 1547, 659, 1171, 1293 and 1109. Their column codes are distinct. One hand check is to give each row the sorted numbers of pins shared with the other four rows.

| Row | Shared pin counts |
|---|---|
| A | 2, 3, 3, 3 |
| B | 1, 2, 3, 4 |
| C | 2, 3, 3, 4 |
| D | 1, 2, 3, 3 |
| E | 2, 2, 3, 3 |

Each row can recover its own name from those four numbers. Then the named test applies. The formal check runs over the row orders directly. The all-lit choice has a separate witness.

## Totals alone

If the plan uses k tests, each pin count lies in 0 through k and the counts sum to 5k. For ten tests, eleven distinct counts would have to be 0 through 10. They sum to 55. We have only 50 appearances. Fewer tests have fewer than eleven available counts. At eleven the [working plan](examples/counts-plan.json) produces

~~~text
8   6   7   1   5   3   4   2   0   10   9
~~~

X9 can be named because it stays dark. Require every pin to light up at least once and the smallest possible sum becomes 66. Thirteen tests buy 65. Our fourteen-row witness has counts 12, 6, 9, 2, 7, 4, 1, 5, 3, 11, 10. With all 52 winners the counts are 39, 26, 31, 12, **17**, 11, 19, 23, 13, 27, **42**. Each appears once.

[Original.exact_inputs](rocq/Original.v) proves the size and total constraints come from the input roster. The formal decision rules therefore reduce to distinctness, with the additional row symmetry check in the unnamed case.

## The wrong count

The first different five-row subset in the stored winner order is 1,239, counting from zero. Its masks are 1547, 659, 1299, 1187 and 1301. Every pin has its own column. Identity and exchanging A with D preserve the set. The exchange trades X4 with X6 and X8 with X10.

The original Python reader also allowed A → B → D → A. A, C and D share X1, X2 and X11. Their images B, C and A share only X1 and X2. A bijection cannot do that. The [small proof](challenge/lean/FirstMiss.lean) enumerates all surviving orders and checks those numbers. [Rocq](challenge/rocq/FirstMiss.v) checks the same claims.

Why did we miss it? The Python algorithm uses group intersection counts. They suffice because knowing the counts for all groups determines the count for each exact binary pattern by inclusion and exclusion. Single-row and full-set intersections cannot change when these rows are permuted. For intermediate groups the first reader tested only a group whose sorted image compared greater. That skips redundant work for a two-way trade. In a longer cycle several comparisons can be lost. The corrected program checks every moved group. Rust directly permutes each column bit pattern.
