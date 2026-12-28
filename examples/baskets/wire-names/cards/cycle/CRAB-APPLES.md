# B94 companion · The extra wiring

[Desk](../../index.html) · [Card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Proofs](../../MAP.md) · [Evidence](../../results/drift.json)

## Can a reader get every uniqueness verdict right but count possible wirings incorrectly?

Every four- and five-row subset of the original 52 winning rows. Compare all decision bytes.

**Differ** · 2,337 counts differ. Every uniqueness decision matches.

First disagreement at five-row index 1,239 from zero. Three maps reported. Only two work.

- [Python](../../survey.py) · The initial test compares intersection sizes in just one order direction. Longer cycles can evade that test.
- [Rust](../../wires.rs) · Build all eleven pin signatures and count every row permutation preserving the set.

**Shared assumptions** · The same B94 winners in the same order. One unknown wire permutation. A zero signature is a real observation.

The survey is finite. An additional Lean and Rocq test checks the two surviving orders in this specific case.

From the wire-names folder, run `python3 -B drift.py --check`.

The [map](../../MAP.md) describes the recorded digest.

`ac7965093bfc9f02996d249934816e7c38f9f85901cc0e474671b93f4886cc0d`
