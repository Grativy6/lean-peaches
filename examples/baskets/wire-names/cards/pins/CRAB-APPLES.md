# B94 companion · Names on the wires

[Desk](../../index.html) · [Card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Proofs](../../MAP.md) · [Evidence](../../results/survey.json)

## Can we recover every pin after losing row names?

All 270,725 sets of four winning patterns and 2,598,960 sets of five. Include the all-active flag.

**Match** · 481,817 five-row sets survive. No four-row set survives.

Two orders, both builds. Test a swap at equal totals.

- [Python](../../wirecheck.py) · Separate all 55 pin pairs. Test row orders by intersection sizes.
- [Rust](../../wires.rs) · Build column masks and act directly on them with all 24 or 120 row permutations.

**Shared assumptions** · Same 52 winners and row order. One fixed wire permutation.

Only fixed permutations. No physical device was inspected.

From the wire-names folder, run `python3 -B wirecheck.py --check`.

The [map](../../MAP.md) describes the recorded digest.

`7627dad101f131656720ce132f87e37d2dda6dcac992d7ceb82a30b250d2b17f`
