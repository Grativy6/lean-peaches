# B54 · Read the total first

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../total-first/MAP.md) · [Record](../../results/rows54.json)

## When can a recipient stop after the total?

Plans through five bits with up to three small groups. All prefixes and pages of the five-group example for widths zero through seven.

| Reader | Method |
|---|---|
| [Python](../../counts.py) | Allocate literal slots in aligned blocks. Read a prefix by listing its possible completions. |
| [Rust](../../../total-first/stop.rs) | Compute a block price, binary-search the first feasible width and test intervals against received bits. |

**Shared inputs** · Same deadlines, canonical ordering of blocks, and leading-bit convention.

**Match** · 12,139 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

The six-bit word 001001 starts with 00. The first two bits identify six. The last four select its tenth ledger.

Changing reply 11688 in memory must identify its position. The original answer is `packet 00 1001 001001`.

**Boundary** · A word can point inside a reserved block without naming an assigned ledger.

Find ExactLaw in the [paired statements](../../../total-first/common/TotalFirst.terms).

[Original replay](../../results/original54.txt) · [Earlier check](../../../total-first/check.py)

With your shell in the-hidden-switch, run `python3 -B counts.py 54`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`c0ddba7dae4e9517b1463823b4d4cfdcda72f767e9188f76658453531e140b76`
