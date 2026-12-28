# B74 · Two midpoints

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../two-midpoints/MAP.md) · [Record](../../results/rows74.json)

## Do the same arms keep touching the same gaps?

63 valid fields at 1,001 settings each. Compare turns, both contact masks and touches at the boundary.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Price each site against two pivot equations, then assemble masks. |
| [Rust](../../../two-midpoints/corners.rs) | Build arms through displaced corners and test cross products. |

**Shared inputs** · Four fixed anchor rows, same settings and same equality rule.

**Match** · 74 queries · 11 invalid. Two builds · queries in both orders · changed reply located.

There are six distinct full replies. Changing just one non-anchor can give six, seven or eight hits on the same motion.

Changing reply 2 in memory must identify its position. A sample from that request is `[500, 441387812369, 243833139908, 144115188080052229, 2395915001761103872, 2377900603255818240]`.

**Boundary** · The altered fields test an existing path. The best path on each new field is a separate question.

Find FormulaLaw in the [paired statements](../../../two-midpoints/common/TwoMidpoints.terms).

[Original replay](../../results/original74.txt) · [Earlier check](../../../two-midpoints/check.py)

With your shell in same-gaps, run `python3 -B compare.py 74`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`bad36d41cc4da19787413f991b9bb1dd9535c2dc997b0832a08266d5b407abdf`
