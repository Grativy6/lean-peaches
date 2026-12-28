# B62 · Five faces at 42

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../five-faces/MAP.md) · [Record](../../results/rows62.json)

## Which triples identify every order?

205 sheets from the eight orders. Every triple, all query orders on three sheets and each single flip.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Group strings by observed answers. Try all 128 normalized completions in scope. |
| [Rust](../../../five-faces/queries.rs) | Use column codes and the smaller balanced triangle to add a parity bit. |

**Shared inputs** · Eight distinct rows, labels read from right to left.

**Match** · 7,910 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Five triples work on the original. A one-bit change breaks the opposite-row condition.

Changing reply 3 in memory must identify its position. The original answer is `11111111`.

**Boundary** · The five-triple guarantee requires opposites and all four patterns on every pair.

Find StructureLaw in the [paired statements](../../../five-faces/common/FiveFaces.terms).

[Original replay](../../results/original62.txt) · [Earlier check](../../../five-faces/check.py)

With your shell in the-lost-slip, run `python3 -B compare.py 62`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`34d8787023366bc480e9993c29fbf565e66fc933eb67ddb8089cfacf7df306a8`
