# B46 · Last line out

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../last-line-out/MAP.md) · [Record](../../results/rows46.json)

## Can every pair of edits behave additively while all three do something new?

All removal batches on sets of up to three nonempty lines and selected duplicate and empty rules. Includes the three-name triangle.

| Reader | Method |
|---|---|
| [Python](../../changes.py) | Enumerate all orders and their exact failed rules. Search directly for minimal joint effects under the chosen edit. |
| [Rust](../../../last-line-out/rust/batches.rs) | Accumulate failure sets by subsets. Close pairs of rules under simultaneous failure and count schedules by factorial weights. |

**Shared inputs** · Same checklist, named rules, positions and meaning of removing a rule.

**Match** · 795 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Singles predict 18 passes after deleting the three rules. All 24 pass. The last six start with the broad quote.

Changing reply 662 in memory must identify its position. The original answer is `was 12 singles 6 extra 6 now 24 first 7 waiting 7 order 1,2,3,4`.

**Boundary** · Only complete line deletions are tested here. Shortening a line is a different edit.

Find TriangleLaw in the [paired statements](../../../last-line-out/common/BatchChange.terms).

[Original replay](../../results/original46.txt) · [Earlier check](../../../last-line-out/check.py)

With your shell in the-hidden-switch, run `python3 -B changes.py 46`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`1ef39dfa68eda55d0669e473e5a2781dd4bbda64f4b9918ecf46d481e25d2636`
