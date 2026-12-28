# The lost wire

[#001](../../../../peachedex/guide/001.md) · [#150](../../../../peachedex/guide/150.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**A known repair involved one held input. Without its label, how many devices fit the old readings? Does observing the repaired device identify the fault?**

Eight independently settable binary leads, one stable two-read behavior, all old replies accurate under one held lead. The repaired instrument is reliable. Distinguish functions and (lead, held value) pairs.

[Python](check.py) · Tabulate full responses as integers. Duplicate the surviving half for each held value. Recover admissible faults from changed inputs and insensitive leads. Index the decision tree by the actual answer prefix.

[Rust](reader.rs) · Normalize essential variables, replay each proposed clamp on fourteen settings, infer the visible reader by lookup, check every input. Compare every pair of restored paths through their first difference.

**Shared inputs** · Same name and trial conventions, one-lead physical model, fixed lists and two supplied policy tables. Both test the proposed plans. Neither reader alone establishes their optimality.

**Match** · Changed nonconstant old behavior makes the fault unique. A constant can leave two causes. Seeing a literal before repair leaves 211 possible originals, more than the 129 behind an all-dark view.

Paired proofs give the fault criterion, the two-way exception, a failed weakening and the fourteen-input handoff. Historical counts and recovery costs require separate finite arguments. No hardware was measured.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py lost-wire
~~~

Related experiment by Christopher D. Pang and Hearthline, Room B. It has a separate question from the original numbered entry.
