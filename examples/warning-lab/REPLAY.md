# How to replay the warning bit lab

[Guide](README.md) · [Study map](MAP.md) · [Offline reader](index.html)

## Verify the files

Run this in the repository root on a system with sha256sum.

```sh
sha256sum -c checkpoints/warning-lab.sources.sha256
python3 -B examples/warning-lab/check_all.py
```

The second command uses only Python 3.11+ and reads the 167 saved proof records. It matches the hashes of their Lean inputs, checks the named axiom lists against the allowed set and verifies that both replay outcomes are present. It does not run a proof checker or establish how the original measurements were made.

## Compile all recorded modules

The lab uses [Lean 4.37.0-rc1](lean-toolchain) and [this Mathlib revision](lakefile.toml). Use an existing compatible Lake environment. The replay scripts do not install dependencies. For example, from the repository root with the matching dependencies already installed, run

```sh
lake env python3 -B examples/warning-lab/check_all.py --compile --jobs 2
```

With the corresponding Lean toolchain on PATH and the built Mathlib packages on LEAN_PATH, the same command works without the `lake env` prefix. Set `--jobs 1` for less concurrent memory use. Several modules can need multiple GiB apiece. This is a substantial build. To inspect just one result, use a chapter replay below.

The compiler check builds each of the **1,939 distinct pinned modules** once in temporary storage. Study folders share earlier sources. Multiple modules can have the same filename with different contents. The driver selects the version required by each pinned import and keeps those variants separate. It compares the resulting reports with each record, covering **10,904 distinct target names**. The counts include helpers and repeated studies can overlap. Display generators and teaching examples outside the recorded imports have their own tests.

## Replay a proof export

From a prepared checkout with the same toolchain, the following examples use leanexport, leanchecker and lean4lean. The two readers receive the same proof export. Their agreement does not give two independent mathematical derivations.

```sh
lake env python3 -B examples/warning-lab/work/claim-window-exact-period/check.py --controls
lake env python3 -B examples/warning-lab/work/claim-window-finite-bases/check.py --controls
lake env python3 -B examples/warning-lab/work/room-a-stripes/check_joint.py EveryDepthAudit
```

The controls use Bash. An expected rejection is a deliberately false neighboring claim. To compile a single main study without either export reader, use that study’s `check.py --compile-only` when supported. Each [study map](MAP.md) names the matching driver, any additional audits and the finite checks. The four 4.24.0 workshops referenced in the cross-study notes keep their original separate toolchain. The bridges in this lab use the lab toolchain.

The public copies of two stripe proof files omit a total of five trailing spaces. The first 28 affected exports and [37 additional exports](receipt-archives/2026-12-22-room-a-stripes/additional-exports.json) were regenerated from the cleaned sources and matched the earlier export digests. The [edition record](receipt-archives/2026-12-22-room-a-stripes/edition.json) lists both input hashes for each file. The checker reconstructs the earlier bytes in memory and verifies the revised pins. The original proof-reader results apply to those same exported bytes.

The [stripe study](work/room-a-stripes/MAP.md#recheck-the-stripe-results) has 96 checked batches through [LaneAudit](work/room-a-stripes/LaneAudit.lean). Its [evidence directory](receipt-archives/2026-12-22-room-a-stripes/MAP.md) retains the relative paths used by the checks. In the two original stripe replay scripts, the missing-environment message names a local setup script. Supplying LEAN_PATH as above provides the required setup. Use the commands above from the repository root or run the individual scripts in their study folders.

The original seventeenth-block draft reused a theorem name from another study. The edition here uses `Window.OddSurvey`. Its [206-target replay](work/claim-window-many-blocks/replayed.json) and the [follow-up](work/claim-window-priced-nodes/MAP.md) use the same distinct names.

For [LaneAudit](work/room-a-stripes/SEVENTEEN.md), the initial second-reader run timed out. It finished separately on the same export. [The two records](receipt-archives/2026-12-22-room-a-stripes/LaneAudit.json) count as one proof batch. Run `python3 -B work/room-a-stripes/seventeen_replay.py` in this directory to check the joined evidence or add `--fresh` for both readers. The latter can take hours.

## What was checked for this edition

The release build compiled all 1,939 modules and compared the target names and axiom lists with the 167 saved records. Both proof readers checked each chapter when its record was created. The combined build uses the recorded reader results and does not rerun every historical export. The published source normalization above has an additional byte-for-byte export check.

The 43 earlier experiments retain their browser checks. The 38 added lab pages were checked offline along with the updated lab gallery. The interactive tests use Chrome, Node and Playwright. [Fixed lamps](../before-one/fixed-lamps/README.md) has a separate build and browser check outside these totals.

To reproduce the newest arithmetic and screen checks from the lab directory, try

```sh
python3 -B work/claim-window-three-turns/survey.py
python3 -B work/claim-window-prefix/survey.py
python3 -B work/room-a-stripes/seventeen_check.py
node work/claim-window-three-turns/browser.cjs
node work/room-a-stripes/seventeen_reader.cjs
python3 -B work/claim-window-exact-period/survey.py
python3 -B work/claim-window-finite-bases/survey.py
python3 -B work/room-a-stripes/returns_check.py
node work/room-a-stripes/again_reader.cjs
```

For a desktop or phone layout check of the gallery, run `node browser.cjs` from this folder. Mathematical statements, finite computations and the way the page displays them are separate claims.
