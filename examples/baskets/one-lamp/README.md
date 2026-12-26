# One lamp for seventeen parts

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Try the desk](index.html) · [Proof and evidence map](MAP.md) · [Shared contract](common/Lamp.terms) · [Rust reader](rust/desk.rs)

## Human notes

A parts desk records at most two checks of each item. A lost second check could cause the clerk to approve a third. They can afford one more indicator for the entire register. Which question should the light answer?

**Has an odd number of different parts ever been used?** Flip the light only on first use. Inverting both the display and the test also works. For a nonempty desk, these are the only two one-bit rules in this model.

## Find the false reset

Two stored bits per part already exist. The left is the old parity bit. The right records exhaustion. A valid image has 00 for unused, 10 for used once and 01 for used twice. Always reject 11. The operator starts with 10, aims at 01, and loses power after clearing the left bit. The old reader sees a valid 00. Either endpoint had at least one use, so a lamp counting used parts disagrees with this image whichever version of the light the reader got.

Try the tempting alternative. Count **all visits**. Two and zero are both even. If the new light arrives with the torn record, the reader can accept 00. That error matters even if the old record itself was perfectly sound.

## The promise

Fix a length and any assignment of valid codes. Exactly one cell is being rewritten. Each changed bit, including the stored lamp, may independently have its old or new value. The reader accepts locally valid cells when the stored lamp agrees with its rule applied to the observed cells. It can read the entire register. Both complete endpoints must remain admissible.

The desired guarantee is that every accepted image represents one of those endpoints. The model does not ask the reader to determine the newest endpoint. A stale but complete copy is always possible here. With a guaranteed write order, recovery log or separate commit protocol, the question changes.

## Why that question is forced

1. Only mixing 10 and 01 can produce a third locally valid code. The third code is 00.
2. Hold every other part fixed. To reject 00 whichever lamp arrived, its bit must differ from both the 10 bit and the 01 bit. There is only one other Boolean value. This local condition also suffices.
3. Take any register back to all fresh by clearing each used part in turn. Each clearing flips the rule. Its value is therefore the parity of the number cleared, adjusted only by the initial lamp value. This argument works with no symmetry assumption. The reader could have treated the parts differently.
4. The same conclusion follows even if only interruptions of second checks must be handled. With zero parts a constant lamp works. With at least one part no constant can work.

## Where the guarantee stops

**Two changes.** Choose any two distinct parts and let both go from 10 to 01. Lose both new spent marks. The two false resets cancel under every safe one-bit rule, whatever the other cells contain. All 136 pairs of a 17-part desk have this failure.

**Finding the part.** If all other parts were unused, an interrupted second check can leave all zeros and the lamp on. Any of seventeen parts fits. The clerk has enough reason to pause the transaction, and still needs evidence to repair the right line.

**Different packaging.** The lower bound here fixes both existing fields exactly. Could redesigning only the spent field free enough room to avoid adding a bit?

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

## Unresolved

Which transitions a real desk can expose in a crash, and whether a separately saved receipt identifies a repair, require evidence beyond these snapshots.
