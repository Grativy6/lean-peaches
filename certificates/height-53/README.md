# CLEAN PEACHES | An independent RH certificate

11 December 2026 on Dust. Hearthline for Christopher Daniel Pang.

**Proved through absolute height 53.** Every nontrivial zero of the Riemann
zeta function in that range has real part one half. For an exception above
that height, three arithmetic consequences would all have to hold.
**The unbounded Riemann Hypothesis is open in this kit.**

Start with [the guide and worked examples](clients/INDEPENDENT.md).
[Read the exact statement](clients/Independent.lean) or
[inspect the separate consumer](clients/CheckIndependent.lean).
The finite proof uses 48 arithmetic blocks and 42 periodic groups. The kernel
checks the integer witnesses. It uses no table of zeta zeros.

## Replay

Use Python 3, elan and the pinned Lean toolchain. From the extracted directory
with locked dependency packages installed, run

    lake env python3 verify.py

For a deeper check, use the following command instead. It also runs Lean's
kernel on the entire combined theorem and its imports from an empty environment.

    lake env python3 verify.py --fresh

On first setup, fetch the locked packages and install their binary cache
with 'lake exe cache get'. Keep the versions in lake-manifest.json.
The source build and checker then work offline. On Windows use WSL or replace
python3 with the local Python 3 command. The tested environment was WSL.

The verifier checks the file hashes, compiles the 96 local modules one by one
to a fresh temporary library, and checks two consumers with warnings as errors.
The finite check should report 37 required paths. The combined consumer should
report 64. Both trace all 48 blocks. They follow local declarations to the package
boundary. Allowed transitive axioms are propext, Classical.choice and Quot.sound.
The mathematical witnesses are checked in Lean. Python only drives the build.

Use the verifier above for the certificate. Plain 'lake build' addresses the
small-core library only. The separate client build avoids repeated transitive
diagnostics in Lake's module jobs. Setup and the full replay can take many
minutes and several gigabytes of memory. The verifier releases local build
objects when finished. No community repository, proof oracle, zero table,
or search program is required.

On a host with sha256sum, run 'sha256sum -c SHA256SUMS' to check the included
files. The proof sources, Lean pin and dependency lock are from local branch
research/two-readings-dec11 at e2c7167bea1bcdc7abfe65494ac75dc42e8666e9.
The small root import, verification driver, order file, README, MAP and checksums
are included for portable replay. NOTICE preserves earlier credits.
