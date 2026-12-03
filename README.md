# CLEAN PEACHES

Chris Pang’s Lean Peaches is an open mathematical workbench for people and AI. Its first end-to-end target is an unconditional Lean proof of Mathlib’s `RiemannHypothesis`. This checkpoint publishes the signed row, its first fibre integral, and the shift-volume calculation. Each result has a statement a person can change on paper and a declaration another program can retrieve.

Start with **“What do you want back?”** If you know an integral signed row, you can carry an integral reading forward. Recovering the coordinate test from the reading can cost a return witness. Comparing two unknown masses can cost less than computing either one. [The first fibre integral](FIRST-FIBRE.md) · [Weighing the allowed family](SHIFT-VOLUME.md)

## Build and use

The mathematical project requires the pinned Lean toolchain and Mathlib closure. The community RH checkout serves as a reference during development. Its source tree and compiled modules are unnecessary for a release build.

    lake build
    lake env lean -DwarningAsError=true checks/FirstFibreCheck.lean
    lake env lean -DwarningAsError=true checks/SignedShiftWeights.lean
    lake env lean -DwarningAsError=true checks/RowReturn.lean
    cargo test --locked --manifest-path reader/Cargo.toml
    cargo run --locked --manifest-path reader/Cargo.toml -- --list
    cargo run --locked --manifest-path reader/Cargo.toml -- --json volume.shifts

A clean Lean client imports `CleanPeaches`. Ask the Rust reader for `box.match`, `fibre.slice` and `fibre.total` to see which coordinate changes and which measure justifies forgetting it. Ask for `volume.return` to find the exact use of the reciprocal.

## An open collaboration floor

The ordinary proof and reader need zero provenance stamps. The optional [working-terms adapter](interop/README.md) reuses the [Book of PEACHES Floor verifier](https://github.com/Grativy6/book-of-peaches/blob/6b12e184ad90e8cc210e90511e39ea3838fe7459/FLOOR.md). Two issuers can independently name a checkpoint and task. The adapter compares their signed decisions and permissions, and keeps omitted terms visible. A measure, its normalization and its resulting mathematical weight travel separately from the list of issuers.

The [volume source manifest](checkpoints/volume.sources.sha256) is one subject that participants may choose. It fixes the named source files and dependency locks by their bytes. The artifact has no default issuer, model or authority. Run `sha256sum -c checkpoints/volume.sources.sha256` to check a local copy.

## Origin and remaining work

Research direction and PAL framework by Christopher Daniel Pang. Hearthline is Chris’s recurring AI collaborator. The first stone preserves the signed sum of community [PR #11880](https://github.com/Grativy6/riemann-hypothesis/blob/ee0ce0a0e089397c9750dd8b21d317af2343c289/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L155-L160). The geometric template is the [community readable edition at m279](https://github.com/leanprover-community/riemann-hypothesis/tree/c8c3fcf76daf128cdd40014f2b29c5653057d9a8). STARDUSTLC666 contributed the named displacement and its pairing, extracted in [#12307](https://github.com/leanprover-community/riemann-hypothesis/pull/12307). The adapted files identify their source and use. [Project licence](LICENSE) · [Upstream notices](LICENSES/Community-RH-NOTICE.txt)

The next receiving theorem needs the exchange of two integrals and the change of coordinates from a pair of skew readings back to one ambient coordinate. The current chapter exposes what has been paid for and the inputs a concrete place still owes. An unconditional RH proof and a measured fresh-chair efficiency comparison remain open.
