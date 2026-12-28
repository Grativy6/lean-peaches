# B22 companion · Where to cut

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../MAP.md) · [Record](../../results/rows22.json)

## How many examples catch every faulty position stamp?

Seven model pairs through length 60. Exhaustive short quote streams. Every pairing of 2, 4, 6, 8, 10, 12 and 14 ordered changes.

| Reader | Method |
|---|---|
| [Python](../../panel_check.py) | Find the first row that meets each requirement. Form interval columns directly from each pairing in reverse endpoint order. |
| [Rust](../../panels.rs) | Accumulate coverage from both ends. Pair the first endpoint with a remaining one and toggle one bit per change. |

**Shared inputs** · Same case definitions, two-office table, line identities, cost convention and order. The earlier readers supply the transport.

**Match** · 124,955 queries · pairing counts through 14 endpoints. Two builds · queries in both orders · changed reply located.

At 42 rows and minimum 15 per side, seven lists suffice. Watching every change can still miss a repeated column.

Changing reply 80250 in memory must identify its position. The original answer is `3 3`.

**Boundary** · The 38,232 count is finite. A suite challenges position-only stamps using correct answers. Hardware and the answers themselves need separate checks.

Find SuiteLaw in [Calibration](../../Calibration.terms)

[Suite checker](../../field.py) · [Formal replay](../../results/all-proofs.txt) · [Additional controls](../../ENGINEERING.md)

From the where-to-cut folder, run `python3 -B panel_check.py`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order. Histogram requests come first, followed by the lengths, payloads and controls.

`b0f4044271bee84da66627f0ca715ffc4ae2bdacefb5780a75ec1ccaf7e54eed`
