# CLEAN PEACHES

Chris Pang’s Lean Peaches is an open mathematical workbench for people and AI. Its first end-to-end target is an unconditional Lean proof of Mathlib’s `RiemannHypothesis`. This checkpoint carries the signed row through the complete coordinate-box estimate at a measured place. Each result pairs a Lean declaration with a question a person can change on paper. A Rust calculator counts the multipliers in the finite residue example.

Start with **“What do you want back?”** If you know an integral signed row, you can carry an integral reading forward. Recovering the coordinate test from the reading can cost a return witness. Comparing two unknown masses can cost less than computing either one. [The first fibre integral](FIRST-FIBRE.md) · [Weighing the allowed family](SHIFT-VOLUME.md) · [A point and its label](FIXED-QUADRIC.md) · [Where one power of scale goes](CONTENT-SCALE.md) · [How an ideal pays for the box](UNIT-BOX.md)

## Build and use

The mathematical project requires the pinned Lean toolchain and Mathlib closure. The community RH checkout serves as a reference during development. Its source tree and compiled modules are unnecessary for a release build.

    lake build
    lake env lean -DwarningAsError=true checks/FirstFibreCheck.lean
    lake env lean -DwarningAsError=true checks/SignedShiftWeights.lean
    lake env lean -DwarningAsError=true checks/RowReturn.lean
    cargo test --locked --manifest-path reader/Cargo.toml
    cargo run --locked --manifest-path reader/Cargo.toml -- --list
    cargo run --locked --manifest-path reader/Cargo.toml -- --record quadric.place
    cargo run --locked --manifest-path reader/Cargo.toml -- --multipliers 12 -6 9

A clean Lean client imports `CleanPeaches`. The question `content.box-scale` explains the exact scale dependence in terms of one unit-box integral. Ask the Rust reader for `box.match`, `fibre.slice` and `fibre.total` to see which coordinate changes and which measure justifies forgetting it. Ask for `volume.return` to find the exact use of the reciprocal. Use `chart.marginal` for the exact mass over all parameters and `quadric.bound` for the upper bound on one parameter.

## An open collaboration floor

The ordinary proof and reader need zero provenance stamps. The optional [working-terms adapter](interop/README.md) reuses the [Book of PEACHES Floor verifier](https://github.com/Grativy6/book-of-peaches/blob/6b12e184ad90e8cc210e90511e39ea3838fe7459/FLOOR.md). Two issuers can independently name a checkpoint and task. The adapter compares their signed decisions and permissions, and keeps omitted terms visible. A measure, its normalization and its resulting mathematical weight travel separately from the list of issuers.

The [current source manifest](checkpoints/unit-box.sources.sha256) fixes this release. Check it with `sha256sum -c checkpoints/unit-box.sources.sha256`. An unchanged question keeps its original exchange record by default. To adopt that same question under the current checkpoint, use `--record-at unit-box chart.label`. Previous subjects include the [content-scale revision](https://github.com/Grativy6/lean-peaches/tree/6bfc1a03294609fa3a1bee1f806297e78eec4ce4), the [original fixed-quadric revision](https://github.com/Grativy6/lean-peaches/tree/43882a94556f76c9751e3e33bb1d6f35f8e5dd79) or the [earlier volume revision](https://github.com/Grativy6/lean-peaches/tree/72ff8d5454147216eb5fe557e3e69f620ceb7772) with its matching manifest. Keep the committed source tree beside its own file checks.

## Origin and remaining work

Research direction and PAL framework by Christopher Daniel Pang. Hearthline is Chris’s recurring AI collaborator. The first stone preserves the signed sum of community [PR #11880](https://github.com/Grativy6/riemann-hypothesis/blob/ee0ce0a0e089397c9750dd8b21d317af2343c289/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean#L155-L160). The geometric template is the [community readable edition at m279](https://github.com/leanprover-community/riemann-hypothesis/tree/c8c3fcf76daf128cdd40014f2b29c5653057d9a8). STARDUSTLC666 contributed the named displacement and its pairing, extracted in [#12307](https://github.com/leanprover-community/riemann-hypothesis/pull/12307). The adapted files identify their source and use. [Project licence](LICENSE) · [Upstream notices](LICENSES/Community-RH-NOTICE.txt)

The measured chart bound reaches the ordinary ideal series at the exponent earned by the paired dimension. The remaining upper arguments on the path to RH and the measured fresh-chair efficiency trial are separate work. [Which reference proof actually uses this result](UNIT-BOX.md#why-this-joint-is-on-the-rh-route)
