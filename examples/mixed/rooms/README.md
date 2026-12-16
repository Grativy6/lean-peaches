# What can a later reader recover?

[The twelfth question](../README.md) · [Proof map](../MAP.md) · [The original score](../../seven/README.md)

## Seven counts can beat ten

Room A studied counts made on the surviving list, with the original prime report still available. Keep the question of identifying the design. At six visits, remove 32 and 33 from A, and 31 and 34 from C. Those two entries of C were adjacent because C never had 32 or 33.

| Original | All missing numbers after the cut | Missing last digits | Missing remainders modulo 7 |
|---|---|---|---|
| A | 1, 32, 33, 64 | 1, 2, 3, 4 | 1, 4, 5, 1 |
| C | 31, 32, 33, 34 | 1, 2, 3, 4 | 3, 4, 5, 6 |

Last-digit counts coincide. Seven bins separate these two remnants. At any positive multiple of six visits, [seven is least for up to three consecutive losses](FourLost.lean). Four losses can defeat seven. The [square-total shortcut](After.lean) for intact rows can fail after one loss.

For a single modulus $q=2^v u$ with odd $u$, consider every budget through $D$ and every known length. Ask to preserve recovery whenever the full surviving list and original prime report suffice at that length and budget. [The exact criterion](Threshold.lean) is $v\ge1$, $u\ge5$, and $D+2<2^{v+1}$. To guarantee recovery at every length also require $D<14$. At the boundary the full lists themselves can coincide.

## When the no has an address

In [Room B’s example](Handoff.lean) at most one source entry has gone missing. The first questions are 1, 16 and 32. One reply says no, and the other two are blank. There will be one final batch with reliable replies. A handoff note may depend only on the position of that no.

| What the next reader keeps | Least worst-case size of the last batch |
|---|---:|
| Only that one answer said no | 4 |
| One bit indicating whether it was at 32 | 3 |
| The exact position | 2 |

Every initial position of the no is compatible with all three designs. Keeping its address still saves questions. The handoff changes the remaining investigation while the number of candidate designs stays the same.
