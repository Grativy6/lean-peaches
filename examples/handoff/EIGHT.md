# Which reading changed?

[Chapter](README.md) · [Try it](index.html) · [Proof](EightMinimum.lean) · [Replay](MAP.md)

**Eight is the exact minimum.** We keep the Porch’s four axes and labeled comparisons. The receiver can locate and repair any one silently changed value, recognize an unchanged packet and recover the distance for every other comparison. All eight slots are ordinary distances. Both checks are eligible for the error.

Choose the measurements before seeing the geometry. Each compares two allocations of the same report. Different measurements may use different reports. We allow arbitrary real inner product lifts, including irregular and collapsed ones. The guarantee assumes exact values and intact labels.

## The same seven numbers have two stories

Try **Same seven · Q = 84**, then **Q = 94** in the [offline exercise](index.html). These are the squared readings, with the same first seven in both cases.

| AB | AC | AD | BC | BD | CD | P | Q | What to repair |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 2 | 2 | 4 | 2 | 2 | 2 | 4 | 84 | AD should be 2 |
| 2 | 2 | 4 | 2 | 2 | 2 | 4 | 94 | P should be 6 |

Both stories come from real points. For the first use four perpendicular unit vectors as the pair sums. For the second replace D by the negative of A. The only original edge that changes is AD. The first seven received values are one error away from either truth. Q separates them.

This shows why the Porch’s particular seven can fail. The lower bound below covers **any** seven.

## Why seven cannot guarantee correction

Suppose a plan of $n$ readings corrects one unmarked substitution for every possible lift. Set its first reading aside. Consider two geometries whose remaining readings agree everywhere except possibly one known erased slot.

Build a single packet. Use the first reading from the second geometry and all remaining readings from the first.

- The first geometry sees at most one change, in the first slot.
- The second sees at most one change, in the erased slot.

The decoder receives the same packet either way. Its answers must therefore be right for both geometries, so the geometries agree on every requested distance. In other words, the remaining $n-1$ readings survive one known erasure. [The Porch proved](GeometricParity.lean) that this requires at least seven readings, using a six-parameter family of genuine Euclidean configurations. Hence $n\ge8$. Lean also treats the empty plan.

The target matters. If we only wanted to protect one particular number, three copies could do that. We require recovery of the whole labeled hidden metric.

## How the eighth measurement works

Use the Porch’s first seven probes without changing their labels. Keep one net A and eight cancelling pairs, for **17 marks**. Park six pairs on A for those seven probes. Each of the first six compares two splits that share a letter. The common contributions cancel. The seventh compares AB with CD.

For the eighth, compare **one pair on A and seven on B** with **three on C and five on D**. Both allocations spend the same eight pairs. No extra marks and no new report are needed.

Write $x_{ij}=\|q_i-q_j\|^2$ for the squares of the six pair-sum distances. P and Q below are also squares. The respective differences of allocations are $(1,1,-1,-1)$ and $(1,7,-3,-5)$. Expanding with the Porch’s distance formula gives

$$
P=-x_{AB}+x_{AC}+x_{AD}+x_{BC}+x_{BD}-x_{CD},
$$

$$
Q=-7x_{AB}+3x_{AC}+5x_{AD}+21x_{BC}+35x_{BD}-15x_{CD}.
$$

Compute $R$ and $S$ by subtracting the two predicted squares from the received P and Q. If a single square changed by $e$, each position has its own direction in the $(R,S)$ plane.

| Changed slot | R | S | How to recognize it |
| --- | ---: | ---: | --- |
| AB | $e$ | $7e$ | $S/R=7$ |
| AC | $-e$ | $-3e$ | 3 |
| AD | $-e$ | $-5e$ | 5 |
| BC | $-e$ | $-21e$ | 21 |
| BD | $-e$ | $-35e$ | 35 |
| CD | $e$ | $15e$ | 15 |
| P | $e$ | 0 | Only R is nonzero |
| Q | 0 | $e$ | Only S is nonzero |

Two zeros mean no change under the promise. Otherwise the direction gives the slot, including its sign convention. Subtract $e$ from that reading. The six restored squares answer [every within-report comparison](PAIR-SUMS.md#even-a-crooked-triangle-keeps-a-complete-record).

In the Porch’s irregular example the clean squares are $(4,9,26,13,18,29,33,597)$. Change AD from 26 to 43. We get $(-17,-85)$, whose ratio is 5. The decoder restores 26 without being told which entry changed.

## Why two pairs change the price

The [Porch’s second construction](ONE-LIE.md#back-to-just-two-pairs) needs only **two** movable pairs if we change which comparisons we take. [PairBudget.lean](PairBudget.lean) joins the rooms’ proofs and establishes that two is the exact minimum budget for an eight-reading scheme.

| Maximum cancelling pairs in each comparison | Minimum readings for one unknown error |
| --- | ---: |
| One | **18** |
| Two or more | **8** |

With one pair, each probe gives one of the six edge lengths or a constant zero. For any chosen edge, [two real drawings](Comparison.lean) agree everywhere else. If that edge appears at most twice, their true packets differ in at most two places. A receiver could be handed the same packet one change away from each. It follows that each edge needs at least three readings. Three copies of each suffice. If the first two match, keep their value. If they differ, the third must be correct. Compare the restored values with the received ones to locate the error.

With two pairs we can already measure combinations of edges. The extra comparisons protect several distances at once. The two rooms’ definitions of successful correction agree, so we can use the Porch’s two-pair construction directly.

## A correct answer to a different eighth question

Try the [same irregular tetrahedron](PARITY.md#take-all-seven-readings-in-one-report) with both eight-pair designs. Put the spare pairs on A to keep the first seven readings identical.

| Design | Allocation difference in A, B, C, D order | Correct eighth square |
| --- | --- | ---: |
| [Porch, four moving pairs](ONE-LIE.md#keep-the-seven-and-add-one) | $(1,2,-4,1)$ | 186 |
| Dust, eight moving pairs | $(1,7,-3,-5)$ | 597 |

Each decoder sees the other packet as an error in the last slot. Each would change a perfectly good measurement by 411. **Keep the question with the number.** The two answers come from different comparisons, so swapping them violates the fixed-label premise.

## Limits

The Lean decoder accepts ordinary distances. It maps a negative received value to an impossible square of $-1$ before correcting so that a sign flip cannot slip through. The page and Python example work directly on squares.

Two wrong values can mimic one wrong value in another geometry. In the first row above, changing Q from 84 to 94 as well as changing AD would make the second story look right. Exact correction under the one-error promise gives no general guarantee of detecting two errors. Rounded and noisy measurements are outside the theorem.
