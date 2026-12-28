# B70 companion · Same gaps, different rules

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../MAP.md) · [Record](../../results/census.json)

## When can two finite arms with one joint reach four cells?

Every quartet of distinct field rows and every multiset of four on a five-by-five grid.

| Reader | Method |
|---|---|
| [Python](../../census.py) | Use signed triangle areas. Identify an interior point or a parallelogram. |
| [Rust](../../supports.rs) | Minimize three competing projections over each quadrant of directions. |

**Shared inputs** · Same coordinates, axis-aligned squares, full width and finite joint convention.

**Match** · 578,325 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Of 557,845 field quartets, exactly 23 fit at unit width with no room. Each uses rows 1, 4 and 24.

Changing reply 2 in memory must identify its position. A sample from that request is `(0, 188, 9)`.

**Boundary** · The finite counts come from readers. Lean and Rocq separately characterize the boundary and its 23 choices. Four-at-a-time tests can miss a failure at five.

Find PreciseLaw in [Boundary](../../Boundary.terms)

[File reader](../../gate.py) · [Formal replay](../../results/joint.txt) · [Additional controls](../../ENGINEERING.md)

With your shell in same-gaps, run `python3 -B census.py`.

SHA-256 covers each field header, four-byte index rows and 13-byte answers in order. See census.py.

`d70fd2e6764dce833d9e4ff5018c15a17e6d5e2bbd307f928684867ba806ce7f`
