# B17 · The cost of changing hands

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Studio](../../index.html) · [Proofs](../../../moving-the-grant/MAP.md) · [Record](../../results/rows17.json)
[Original executable check](../../../moving-the-grant/check.py) · [Original proof and program replay](../../results/original17.txt)


## What must wait while one unit changes hands?

48,400 ordered changes of full four-desk plans and six malformed cases. The 220 prior plan IDs are also checked.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Compare coordinatewise bounds to all 16 activation masks and count prior spending vectors. |
| [Rust](../../../moving-the-grant/rust/transition.rs) | Evaluate a direct rollout and an intermediate grant, including incompatible prior spending. |

**Shared inputs** · The catalog source is identical to B16. Both stages assume real separation in time.

**Match** · 48,406 rows · 48,406 distinct requests. Two builds · both orders · one changed reply located.

On the switch from plan 17 to plan 70 the peak is ten and the common middle grants total eight. Four of sixteen direct version choices exceed nine. The new plan fails if C already used seven.

Row 3811 checks `0 1 7 1 1 1 6 1`. Changing this response in memory must identify that row. [Expected response](../../results/rows17.json).

**Boundary** · The numerical test cannot deliver a confirmation or make spent units available again.

Look for PriceLaw in the Bridge study. From the quiet-line folder, use the command below.

`python3 -B compare.py 17   ·   results/rows17.json`

SHA-256 of compact ASCII JSON pairs, each request and checked answer followed by LF. Reversed input runs restore the original order. A digest binds these rows only.

`ee14c410e638cbf30ae4ae073c4abc11031a95a4b4f46e775c30678b7b9d7c1b`
