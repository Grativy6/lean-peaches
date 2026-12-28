# B71 · The gentlest turn

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../gentlest-turn/MAP.md) · [Record](../../results/rows71.json)

## Which triples can reach the proposed windows for a joint?

Eight full fields. Find a unique quartet if present, then test remaining triples against seven windows.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Project all rectangle corners along directions where their order can change. |
| [Rust](../../../gentlest-turn/transversals.rs) | Eliminate the offset and bound the ratio of normal components. |

**Shared inputs** · Same seven windows, same cells and same order for reporting triples.

**Match** · 15 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

Of 30,856 triples outside the original quartet, 82 fit a line. One pairing of triple and window passes.

Changing reply 1 in memory must identify its position. A sample from that request is `['maximum 4 1', 'quartet 144115188080052228', 'window 6 30 39 50', 'triples 30856 82']`.

**Boundary** · Window feasibility alone does not assert that two directed segments can meet there.

Find SweepLaw in the [paired statements](../../../gentlest-turn/common/GentleTurn.terms).

[Original replay](../../results/original71.txt) · [Earlier check](../../../gentlest-turn/check.py)

With your shell in same-gaps, run `python3 -B compare.py 71`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`3c89f82a59db94e09a99926d27eac383ce105e337e3ec155854163d3bcd26539`
