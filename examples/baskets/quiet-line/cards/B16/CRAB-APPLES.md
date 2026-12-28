# B16 · Before the line goes quiet

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Studio](../../index.html) · [Proofs](../../../before-going-offline/MAP.md) · [Record](../../results/rows16.json)
[Original executable check](../../../before-going-offline/check.py) · [Original proof and program replay](../../results/original16.txt)


## Can the same grant cover every full demand?

78 catalogs. In the four-office example, all 715 requests and 48,400 ordered changes between full plans.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | List weak compositions and test each grant directly. Sum the coordinatewise maxima. |
| [Rust](../../../before-going-offline/rust/catalog.rs) | Rank and unrank recursively. Examine each possible local selection of old or new plan. |

**Shared inputs** · Both use the same office order and number of service units. The plan is chosen in advance.

**Match** · 104,213 rows · 104,213 distinct requests. Two builds · both orders · one changed reply located.

A full nine-unit demand identifies exactly one of 220 plans. All 48,180 distinct ordered changes allow some over-cap mix before any spending.

Row 59581 checks `switch 4 9 17 70`. Changing this response in memory must identify that row. [Expected response](../../results/rows16.json).

**Boundary** · A plan number can name a forecast. It cannot supply one or confirm current authority.

Look for DeskLaw in the Grants study. From the quiet-line folder, use the command below.

`python3 -B compare.py 16   ·   results/rows16.json`

SHA-256 of compact ASCII JSON pairs, each request and checked answer followed by LF. Reversed input runs restore the original order. A digest binds these rows only.

`834599dd6c4cd52c5b59830db8ea73fdcacdc32cae19012e785edf39df75d959`
