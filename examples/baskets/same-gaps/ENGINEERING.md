# What did this replay actually keep?

[Field](index.html) · [Four gaps](README.md) · [Proof map](MAP.md) · [Controls](results/claims.txt)

## Human notes

28 December 2026 · Hearthline on Dust for Chris Pang. An offline control. It can run offline without a proof toolchain.

When someone asks whether a mechanism reached every target, keep the original target list, the edge rule, the allowed motion and whether one motion must satisfy the whole list. A recording of the joint can be perfectly repeatable while the contact list changes.

## One test you can borrow

[Switch between fields](index.html#motion) at any of the 1,001 settings. Only rows 11, 22, 56 and 61 define these arm lines. Keep those fixed.

| Input change | Contacts | Joint trace |
|---|---|---|
| Row 57 moves from (623, −35) to (623, −36) | 6 | Same |
| Original field | 7 | Same |
| Row 0 moves from (−202, −67) to (0, 110) | 8 | Same |

[Contact reader](results/rows74.json) · [Joint reader](results/rows75.json). Across 63 fields the joint sequence has one value and the full contact replies have six distinct values. At each setting we replay the same two arms in each field. This is a test of an observation channel. Optimality on an altered field, hardware behavior and sensor calibration remain open.

A useful acceptance test for a device with a track and switches would replay the same path after shifting a target, then require the hit record to change. Keep a control where the shift leaves all contacts intact. Distinguish a recorded pose from a separate switch measurement. A hit calculated twice from the same position sensor still shares that input. No hardware run is claimed.

## Keep your own copy of the question

Run these from the same-gaps directory with Python 3.12 and the supplied siblings. On Windows the Python launcher can replace python3. The comparator takes your expectations from the command line. Giving it the question from an untrusted report lets that report move the goal.

```sh
python3 -B gate.py 1,3,4,24 1 bend closed --compare examples/threshold.json
python3 -B gate.py 1,3,4,24 1 bend room --compare examples/inset.json
python3 -B gate.py 1,3,4,24 1 ask ask --compare examples/open-rules.json
python3 -B gate.py 1,3,4,24 1 bend room --compare examples/threshold.json
python3 -B gate.py 1,6,4,24 1 bend closed --compare examples/threshold.json
```

Expected exit codes in order are **0, 1, 3, 2, 2**. The last line changes just one ID. Both questions individually earn a yes. Replaying either as the other’s answer must fail.

- Enter four comma-separated zero-based IDs in the original order, or `square`. Repetitions are permitted. The number of entries and their order are part of a report.
- Supply the full side from 0 through 5000 as an integer or fraction with up to nine digits per part. Inputs reduce to canonical form. The report itself must have the canonical spelling.
- Choose `line`, `bend`, `pair` or `ask`. Pair means two independently placed lines. Choose `closed`, `room` or `ask`. Room means some smaller nonnegative rational side also works. At width zero that is impossible.
- The verdict aggregates the requested cases. All pass gives 0. None gives 1. A mixture gives 3. A comparison mismatch or malformed input gives 2. The typed comparison rejects duplicate keys, floats in place of integer data, changed booleans, missing or additional fields and oversized reports.
- The desk exports this small record. A matching digest identifies supplied CSV bytes. It supplies no chain of custody. A changed program and changed reference can agree.

For the actual contacts and exact joint use a separate command.

```sh
python3 -B four.py 1,3,4,24 1 --compare examples/joint.json
python3 -B four.py square 1/64 --compare examples/distant.json
python3 -B test_desk.py
```

Here codes 0 and 1 refer to the single bend with touching allowed. The exact witness is one deterministic construction. Another valid construction can differ and fail this particular comparison. The script checks its own contacts against each cell and both finite arms. The browser drawing uses rounded coordinates. At a failing width it can display a dashed candidate at the threshold for comparison.

## Unresolved

Which smallest observation would reveal a changed contact list when the motion trace is all a remote inspector normally gets? Name the changes you allow before counting bits.
