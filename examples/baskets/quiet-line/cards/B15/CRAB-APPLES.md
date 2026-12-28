# B15 · Same five bits. Different damage.

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Studio](../../index.html) · [Proofs](../../../one-extra/MAP.md) · [Record](../../results/rows15.json)
[Original executable check](../../../one-extra/check.py) · [Original proof and program replay](../../results/original15.txt)


## How many first overruns must repeat a mark?

324 shifted layouts on three to six desks with caps two to ten. Seven invalid requests.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Find equal marks and test each pair of local ranks. Count distinct first-overrun patterns. |
| [Rust](../../../one-extra/rust/range.rs) | Enumerate allocations with a running bit mask of used marks. Compare the complete strips too. |

**Shared inputs** · The numbered family of layouts, shared cap and locally available positions.

**Match** · 331 rows · 331 distinct requests. Two builds · both orders · one changed reply located.

All 13 observed scores from 10 through 22 occur at four desks and cap nine. There is room for 20 marks in the same five-bit field. A separate 20-mark control has no duplicate in the 282 patterns.

Row 113 checks `4 9 12`. Changing this response in memory must identify that row. [Expected response](../../results/rows15.json).

**Boundary** · The counts are allocations. There is no assumed demand distribution or permission to go over.

Look for ExactLaw in the FirstExtra study. From the quiet-line folder, use the command below.

`python3 -B compare.py 15   ·   results/rows15.json`

SHA-256 of compact ASCII JSON pairs, each request and checked answer followed by LF. Reversed input runs restore the original order. A digest binds these rows only.

`7188cb9f9b2a9e1f29c34344affbd04b68fd3e1c0b52bd15bb7fc70135db9261`
