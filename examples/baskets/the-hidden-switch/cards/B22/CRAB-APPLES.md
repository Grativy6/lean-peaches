# B22 companion · The hidden switch

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../MAP.md) · [Record](../../results/rows22.json)

## Can a reader combine two state tests?

42 rows, two states, 7 or 8 lists. All single deletions, plus changes of order.

| Reader | Method |
|---|---|
| [Python](../../cross_check.py) | Compute intervals and test opposite pairs. Build a faulty stamp for a gap. |
| [Rust](../../cross.rs) | Recheck both halves. Find opposite answers by intersecting bit sets for 86 columns. |

**Shared inputs** · Same grant rule, row labels and states. A blind reader sees the list and the mark.

**Match** · 837 queries · 824 single-call omissions. Two builds · queries in both orders · changed reply located.

A 4-bit sender needs 184 calls with eight lists, 228 with seven. Reordering the second-state copies can lose all 936 cross-state checks.

Changing reply 2 in memory must identify its position. The original answer is `227 1872 8 0,0,24,0`.

**Boundary** · The call minimum needs a spare symbol. The 14-symbol minimum and physical resets stay open.

Find DeviceLaw in [Double](../../Double.terms)

[Scope reader](../../scope.py) · [Formal replay](../../results/proof.txt) · [Additional controls](../../ENGINEERING.md)

With your shell in the-hidden-switch, run `python3 -B cross_check.py`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`aa9e9268abccf59dd36e73c7f579c6fe0e2c43e2ada1108c386b7658121d914d`
