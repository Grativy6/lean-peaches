# The Bell at the Pie Fair

**Christopher D. Pang with Hearthline · 25 December 2026**

[166 · Play the fair](index.html) · [167 · Under the Cloth](covers.html) · [Proof map](MAP.md) · [Replay](#replay)

Mara took down the leaderboard. Now every chalkboard between two stalls reads **1**. Each baker sold either zero pies or one pie. Exactly one board is wrong. Jo, from the school paper, asks whether it should say zero or two.

Before opening any books, decide what you want Jo to learn.

## The bell

Mara has the total. In an odd ring of n stalls, every sale contributes to two signs. If S pies sold and the repair is r, then

    2S = n − 1 + r.

Ring high when more than half the stalls sold a pie, low otherwise. The sound tells Jo the repair. At 17 stalls a low bell leaves 17 possible ledgers. Each baker can still have sold either zero or one.

**Try this.** In [the fair](index.html), ring the bell and then let Mara change the sign in sight of the crowd. Who knows everybody’s sales now? An exposed zero or two pins down its two neighbors. Each remaining one forces the next sale. Even a reader allowing arbitrary nonnegative integer sales can recover the whole corrected odd ring.

### If Jo has to do the counting

Each true one flips the sale. The fault is the only equal pair. Pick which sign is wrong and the starting sale. Everything else follows. Three stalls give the all-flip failure from [Three Reviewers](../christmas-councils/three/README.md). No odd ring can have all its signs correct. No even ring fits exactly one fault.

Let Jo open individual books, choosing each next stall from the answers so far. Start at the first stall she reads. Comparing another stall with the alternating pattern tells her whether the break came before that stall. The possible break positions form an interval. Neighboring positions need opposite repairs. **On a ring, any transcript that determines the repair determines every sale.** Jo can publish just a verdict. Her own observations carry much more.

A decision tree of depth q has at most 2^q leaves. Reading one book and then bisecting the positions reaches the lower bound. A fixed list has to include every stall. For any omission, two ledgers differing only there give opposite repairs.

### Open the ring

Chris asked what happens if the stalls form a line with two ends. There are n−1 signs. The end sales a and b are counted once each.

    2S = n − 2 + r + a + b.

- With odd n, the ends are opposite. The bell still works. The interior forms a ring of size n−2. A fault at either end becomes a fault on its closing sign. Conversely any such smaller ring can be extended by putting the complement of its first book on the left and a copy on the right. On this subfamily an end query gives nothing a reader of the smaller ring could not already get.
- With even n, the ends match. The last book duplicates the first. Fold them together to get a ring of n−1 stalls. At every even length from four up, two ledgers can have the same total and require opposite repairs. Try **1001** and **0110**. A two-stall line is the exception.

| Layout | Ledgers | Books in a fixed list | Adaptive reads, worst case |
| --- | ---: | ---: | ---: |
| Odd ring, n ≥ 3 | 2n | n | ⌈log₂(2n)⌉ |
| Odd line, n ≥ 3 | 2(n−1) | n−2 | ⌈log₂(2(n−2))⌉ |
| Even line, n ≥ 2 | 2(n−1) | n−1 | ⌈log₂(2(n−1))⌉ |
| Ring of 17 | 34 | 17 | 6 |
| Line of 17 | 32 | 15 | 5 |

On the starting **Line** of 17, follow the five highlighted books. Open the two surviving rows. Jo sees the same fifteen interior sales either way. A and Q swap. Each of those two bakers knows their own sale, so each knows what the other sold.

## Under the Cloth

The next question came from the public repaint. Can Mara actually fix the sign and keep every individual sale open?

She puts up covers **before** the repair and leaves them up. An outside observer knows the public rule and sees the final covered positions and the remaining ones. Nobody sees her hand move under the cloth. The observer has no individual readings or other clues. A sale is private here when both zero and one remain possible for that stall. Different stalls can have different pairs of witnesses.

| What the observer knows | Minimum worst-case signs hidden on a 17-stall ring |
| --- | ---: |
| No announcement of the amount. Hide the mistake itself. | 1 |
| Amount known. Mara can privately choose among allowed covers. | 3 |
| Amount known. The fault and amount determine a single public choice of cover. | 4 |
| Amount known. Preserve every baker’s exact odds from a full-support prior. | 17 |

If the repaired numeral is visible, covering other signs cannot help. If the amount stays secret, complement every sale to exchange the two repairs under the same single cover.

### Which three?

With the amount known, each possible fault location gives exactly one ledger. Consider the set of locations that could have produced the observed cover under the actual rule. A covered sign might already be ruled out.

**Every stall remains open exactly when the possible locations contain a triple in increasing order with both gaps odd.** Start at the first possible location. If all locations have its parity, the first sale is forced. Otherwise take the first location of the other parity. Without a change back, the sale at that cut is forced. In the other direction, for any stall at least two of the three locations give opposite sales.

In [the experiment](covers.html) compare **1, 2, 3** and **1, 3, 5**. Then keep 1, 2, 3 covered and switch from a private choice to **Always start at the mistake**. Now the first covered sign identifies the repair. Among all 680 three-element sets on the 17-stall ring, [204 pass](results/masks.txt) when all three positions remain possible.

### Why a fixed rule pays more

Let m be the number of signs. A line has one fewer sign than stalls. With private choice and m ≥ 3, allow any three consecutive sign numbers containing the mistake. A public deterministic rule instead partitions fault locations by the report people see. Each group must contain at least three possible locations, each within the cover. A budget of B signs therefore works exactly when

    m ≤ B × floor(m / 3).

For sufficiency, split into as many consecutive groups of at least three as possible and balance the sizes. For m = 17 use **3 + 3 + 3 + 4 + 4**. The worst case is four. Even the best three-cover rule would need at least six groups and there is no room for six triples. For a 17-stall line, m = 16 and four still suffices. For m = 1 or 2 no cover keeps every sale open once the correction is announced.

### Privacy can mean more

Suppose all locations start possible after the announcement. The expected total of a particular pair is one plus (r−1) times its fault probability. Preserving every individual sale probability preserves every pair’s expected total, hence every location probability. A single uncovered sign would set one of those probabilities to zero. Covering everything the same way for every fault works.

Lean compares exact rational probabilities as equal-sized bags of tickets, one weight at each position. The odds panel starts with equally likely ledgers and accounts for the differing numbers of available consecutive triples near the ends. It displays fresh hypothetical observations. Combining reports, looking inside the program or watching the repair gives a different observer.

## Where the questions came from

[The Pie Fair](../pie-fair/README.md) by seed01 supplied the neighboring sums and the reason to want privacy. [Three Reviewers](../christmas-councils/three/README.md) supplied the all-flip triangle. The bridge imports both Lean files directly. The question about the line and the follow-up about covering a real repair grew out of the Christmas workshop. Prompter suggested asking how many signs to cover.

## Replay

Download the complete repository, extract it and open either HTML file in this folder. To replay with Lean 4.37.0-rc1 and Python 3.11 or newer, run here.

```sh
python3 -B verify.py
python3 -B verify.py --dual
python3 -B check_ring.py
python3 -B check_line.py
python3 -B check_covers.py
```

The optional second command needs matching leanexport, leanchecker and lean4lean on PATH. Both proof readers inspect one export. Browser experiments and finite Python checks are separate from the kernel proofs. See the [source and result map](MAP.md) for each boundary.
