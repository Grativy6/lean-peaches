# B14 · Seventeen offline marks

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Studio](../../index.html) · [Proofs](../../../offline-desks/MAP.md) · [Record](../../results/rows14.json)
[Original executable check](../../../offline-desks/check.py) · [Original proof and program replay](../../results/original14.txt)


## Can a duplicate detect the tenth copy?

234 layouts through 12 desks and cap 17. Prefix allocations for 60 small layouts, four resets and nine invalid inputs.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Construct each strip explicitly. Count printed marks across every tested prefix. |
| [Rust](../../../offline-desks/rust/branches.rs) | Compute a mark from office and local rank. Inspect the supplied prefix counts. |

**Shared inputs** · The same desk order, rank convention and global limit. Each office must preserve its own count.

**Match** · 24,166 rows · 24,166 distinct requests. Two builds · both orders · one changed reply located.

At four desks with cap nine, all 715 valid allocations are collision-free. The next 282 allocations include 22 duplicates. The other 260 exceed the cap without a duplicate.

Row 5360 checks `merge 4 9 9 1 0 0`. Changing this response in memory must identify that row. [Expected response](../../results/rows14.json).

**Boundary** · A repeated mark is possible on an overrun. A distinct set of marks can also exceed the cap.

Look for ExactLaw in the Isolated study. From the quiet-line folder, use the command below.

`python3 -B compare.py 14   ·   results/rows14.json`

SHA-256 of compact ASCII JSON pairs, each request and checked answer followed by LF. Reversed input runs restore the original order. A digest binds these rows only.

`a7eb4a80985d82484a6d8cc1efad51fad66959b8effef2c81f36bdc55eeeb730`
