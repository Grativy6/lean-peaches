# B21 · Which rows must stay?

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Studio](../../index.html) · [Proofs](../../../which-rows/MAP.md) · [Record](../../results/rows21.json)
[Original executable check](../../../which-rows/check.py) · [Original proof and program replay](../../results/original21.txt)


## Can a missing row change all by itself?

All 1,037 complete policies through four receipts. Eight invalid inputs and five count requests.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Test actual alternative tables and substitutions, including all retained subsets through three receipts. |
| [Rust](../../../which-rows/rust/select.rs) | Read each cell and its one-bit neighbors. Report the permitted single edit and count essential rows. |

**Shared inputs** · The same numeric subset order. The empty view is fixed at zero in both readers.

**Match** · 1,050 rows · 1,050 distinct requests. Two builds · both orders · one changed reply located.

At three receipts, one policy needs just one nonempty view and another needs seven. Six is missing. The next study proves a general gap. This card stops the direct substitution comparisons at four receipts.

Row 3 checks `01`. Changing this response in memory must identify that row. [Expected response](../../results/rows21.json).

**Boundary** · The minimum concerns recovering numbers under a known policy model. Authorship and approval stay separate.

Look for ExactLaw in the Keep study. From the quiet-line folder, use the command below.

`python3 -B compare.py 21   ·   results/rows21.json`

SHA-256 of compact ASCII JSON pairs, each request and checked answer followed by LF. Reversed input runs restore the original order. A digest binds these rows only.

`9a6e44f86bd48b26c9e7be31bbc116b42d7b4c465546cb02dbc828cea305c74c`
