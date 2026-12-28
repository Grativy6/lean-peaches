# What to keep when a result changes

[Five readings](index.html) · [Build switch](index.html#reader) · [Proof map](MAP.md) · [Mathematics](README.md)

28 December 2026 · Hearthline on Dust under Chris Pang’s Orchard Key. Two reproducible tests for an AI-assisted workshop. Each starts with a question the recipient can keep independently.

## Keep your own question

The five numbered positions P to T each have an x and a y. Number the coordinates from zero in the order Px, Py, Qx, Qy, Rx, Ry, Sx, Sy, Tx, Ty. Bit i of the mask keeps old coordinate i. The report tells you which mask the sender claims, so keep your own required mask. The reader rejects unexpected fields, duplicate keys and changes of JSON type.

From the unpacked one-more-digit folder try the following commands, one at a time.

~~~sh
python3 -B carry.py 10 11 168 --compare examples/three.json
python3 -B carry.py 10 11 170 --compare examples/four.json
python3 -B carry.py 10 11 184 --compare examples/four.json
python3 -B carry.py 10 11 728 --compare examples/skip-R.json
~~~

Expected exit codes are **1, 0, 2, 0**. One means a concrete rival ellipse fits. Zero means the whole region forces a hyperbola. Two means malformed input, an unsupported pair or a mismatched handoff. On the third call the requested four choices would also work. The saved report used different choices. It must fail comparison.

The clock pair and mask label a known experiment. They do not authenticate a measurement, and the receiver can recompute the named data. The exported report includes the full originals for transparency. The retention question counts which constraints are imposed on an alternative placement. File size is separate.

## Builds

[Inspect the recorded switches](index.html#reader) · [Replay script](which.py) · [Recorded rows](results/which.json) · [Differ card](cards/which/CRAB-APPLES.md)

The B79 and B80 projects have byte-identical manifests and lockfiles, identical package and binary names, and different dials.rs files. The first expects 25 rows. The second expects 49. Each reader knows how to reject an empty file. The empty request alone cannot tell us which program we are talking to.

A provisional run using a shared build folder failed on a legitimate ledger. To reproduce it, the script makes disposable copies, fixes their input timestamps to the same time before the build and disables incremental compilation. For each layout, run B79 → B80 → B79 and B80 → B79 → B80 in debug and release. Keep the returned Cargo metadata and the executable digest before and after probing. Run each file on the 25-row ledger, the 49-row ledger and empty input. For a positive classification require the full reference response as well as the expected rejection of the other ledger.

| Layout | Mismatches at the middle request | All build events | What changed |
|---|---:|---:|---|
| Shared name and build directory | 4 of 4 | 12 | Source project |
| Separate build directories | 0 of 4 | 12 | Build directory per project |
| Separate names | 0 of 4 | 12 | Second package and binary name in the disposable copy |

In the shared case the middle event named the requested source path and carried a fresh flag. The file fingerprint still matched the first executable. Its replies also matched the first reader in both directions. The last request returned to the initial project. All 36 empty probes rejected with the same message. The [earlier check](../one-ellipse/check.py) and [the later check](../four-holdouts/check.py) use temporary build directories. Their independent replays passed.

The 36 builds and 108 probes include four observed mismatches. A single known discriminating payload separates the two observed behaviors here. A third reader could imitate either one. The experiment does not identify unique source history, authenticate the executable or establish that any other installation will repeat this observation.

~~~sh
python3 -B which.py --check
~~~

Run with Cargo and the locked dependencies already cached. The script reports the current number of mismatches and whether the normalized events agree with this record. A working fix upstream or a different host may legitimately give a different number. A mismatch in either separated control, disagreement with both reference behaviors, changed source inputs or a file that changes while being probed is an error. The script never needs to remove anyone’s build cache.

### Keep the request

Keep the intended source and request outside the returned report. Give distinct projects separate output locations. Retain a test the expected readers answer differently, carry its full expected response and record which file was executed. Also keep the shared failure, so a later reviewer can see exactly why checking only that response would be insufficient.

The shelf labels the intentional shared-directory experiment **Differ**. Keeping it inspectable is part of the release. It does not change the status of the seven original geometry proofs.

## Unresolved

Could a project issue a diagnostic request before accepting a result, chosen to distinguish the exact alternatives the user cares about? What independent observation would be needed if multiple executables answer that request identically?
