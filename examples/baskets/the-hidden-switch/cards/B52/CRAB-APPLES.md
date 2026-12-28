# B52 · Two more reviewers

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../two-more/MAP.md) · [Record](../../results/rows52.json)

## Do the reports force six double flags?

All count rows through four cases and three old bins with targets from zero to one past the total. Ten targets on the 23-case example.

| Reader | Method |
|---|---|
| [Python](../../counts.py) | Enumerate every compatible three-way row split. Enumerate adjacent covers and choose witnesses directly. |
| [Rust](../../../two-more/twomore.rs) | Fill early destinations greedily and calculate an upper bound by covering neighboring groups. Construct a ledger at the requested count. |

**Shared inputs** · Same sample, unchanged earlier flags, two added binary reviewers. Count overlap without revealing identities.

**Match** · 10,244 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

The same reports admit every total from four through eight double flags. Six has ten possible ledgers.

Changing reply 10235 in memory must identify its position. The original answer is `fits 4 8 2,0,1,0,1 4,2,3,2,4 2,0,2,0,0 0,2,0,2,0 4,2,3,2,1 yes 1,2,2,0,1 2,0,3,2,4 4,0,1,0,1`.

**Boundary** · Compatibility does not tell which ledger or which individuals actually generated a report.

Find RangeLaw in the [paired statements](../../../two-more/common/TwoMore.terms).

[Original replay](../../results/original52.txt) · [Earlier check](../../../two-more/check.py)

With your shell in the-hidden-switch, run `python3 -B counts.py 52`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`47857a6eb509c18c2fd3b756596d32a26edd1638f4efc8883cfe9ee1be29e57f`
