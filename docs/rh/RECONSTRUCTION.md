# Ordinary RH reconstruction

[Lean PEACHES](../../README.md) · [Independent height-53 package](../../certificates/height-53/README.md)

This branch builds `CleanPeaches.riemannHypothesis : _root_.RiemannHypothesis`. The signed row from #11880 supplies the rebuilt chart and integral estimate. The credited community reduction supplies the upper mathematical arguments. At the top, CLEAN PEACHES uses one fixed prime class, the principal character and the earlier PAL-RH reflection to reach ordinary zeta. [Walk the argument](THE-RH-ROUTE.md) · [Observed build and scope](BUILD-REPLAY.md) · [Mathlib endpoint](../../CleanPeaches/PrimeEndpoint.lean)

## Check a translation

The [three-clock example](../chapters/BOARD-TRANSLATION.md) demonstrates an optional check of every paired answer in a supplied roster. Only the Rust reader is needed to replay the example.

## Build and inspect

From this source checkout, install the toolchain named by `lean-toolchain`. The Lake lock includes Mathlib, Tau Ceti and their pinned dependencies. All of the community-specific source used by this target ships here. A first build of the supporting libraries can take substantial time.

    lake build CleanPeaches
    lake env lean -DwarningAsError=true Client.lean
    lake env lean -DwarningAsError=true checks/EndpointClient.lean
    lake env lean --run RootPath.lean
    lake env lean --run checks/EndpointTypes.lean

The named-receipt source manifest belongs to [the earlier edition](https://github.com/Grativy6/lean-peaches/tree/63b1c7e2c9b274e362dff8538c4c09aa34a9a1c6). Run `sha256sum -c checkpoints/named-receipts.sources.sha256` in that checkout. The [workshop edition](../../WORKSHOP.md) keeps the earlier source reference intact.

The client checks the exact public type and prints its transitive axioms. The path reader loads proof bodies. It checks paths to the original row, the return test, the fixed-parameter bound, the unit-box sum and the change of scale. It also checks the upper prime-class and reflection steps and checks which original headline declarations are absent from the environment.

## Ask a mathematical question

If someone hands you a decoder and named slips with missing readings, [open the receipt report](../chapters/NAMED-RECEIPTS.md). The same worksheet follows all compatible answers through an edit and lets a recipient check the reply they were sent.

Try [moving one piece](../chapters/CHANGES.md), or [open the worksheet](../../clients/worksheet/README.md) to choose what to change by name. The reader shows the two exact readings and can recover a hidden sign. A recipient can ask Lean to check the observation from their own copy of the starting ticket and the edit they intended.

The [frozen ordinary-RH source](https://github.com/Grativy6/lean-peaches/tree/fabf3fcb9249802a902f8409a716dc897e7ad556) matches the original ordinary-RH manifest. The [signed-change subject](https://github.com/Grativy6/lean-peaches/tree/7c6dc48c7303c458806432d0abdeb8c9dc3f794c) covers the Rust reader and those proof sources. The [worksheet subject](https://github.com/Grativy6/lean-peaches/tree/a27d94bad443ae33ae36626b34a93605522da1d0) adds the Python client and its concrete Lean checks. To adopt the complete named-receipt edition in a Book declaration, use `--record-at named-receipts rh.root`. The [earlier handoff release](https://github.com/Grativy6/lean-peaches/tree/26a8eee99a6295b4128db50f2a949ca078a98575) preserves its own subject.

    cargo test --locked --manifest-path reader/Cargo.toml
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --list
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --record-at ordinary-rh rh.root
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --multipliers 12 -6 9

The finite example admits \(0,4,8\). The general Lean enumeration proves why the stride is 4 and the count is 3. The earlier question records retain the source subjects on which they first traveled. Two participants can explicitly choose the full source subject, name the same theorem and compare their decisions and permissions using the optional Book of PEACHES adapter. The ordinary proof works with an empty stamp list. [Two-participant comparison](../../interop/README.md) · [The unit-box lesson](../chapters/UNIT-BOX.md)

## Origin and scope

For a changed input, start with [the bundle and the moving tag](../chapters/TRANSLATION.md). The reader evaluates the signed expression, follows a shifted address, prices a changed box, opens a local chapter and exchanges answer labels across codebooks. A consultation carries the full source record alongside the short reading delivered to a chair. To build the companion mathematics, run `lake build CleanPeaches.Translation` and `lake env lean -DwarningAsError=true checks/WorkedTranslation.lean`. [Project map](../../MAP.md)

Direction and PAL framework by Christopher Daniel Pang, with Hearthline as his recurring AI collaborator. This is a reconstruction of Levent Alpöge’s formal argument using the community readable edition at m279 and the named local changes. The 797 retained community source modules have their original names. The source ledger records each original and distributed hash. Two modules are changed. `StandardQuadrics` consumes the rebuilt box bound. `OneSidedBound` ends at the proved prime estimate. The original upstream declarations of RH and the general GRH theorem are absent from this proof environment. The specialized endpoint is in `CleanPeaches/PrimeEndpoint.lean`. [Reference source](https://github.com/leanprover-community/riemann-hypothesis/tree/c8c3fcf76daf128cdd40014f2b29c5653057d9a8) · [Notices](../../upstream-notices/NOTICE) · [Attribution](../../upstream-notices/ATTRIBUTION.md) · [Contributors](../../upstream-notices/CONTRIBUTORS.md) · [Source ledger](../../SOURCE-ORIGINS.json) · [Licence](../../LICENSE)

The complete upper argument is large. Module-level inclusion preserves supporting declarations, including some outside the final proof-body path. The [compact stock-Mathlib workbench](https://github.com/Grativy6/lean-peaches/tree/ab545cbb158d5939a789c989eb85746b4d0f1285) is available separately for exploring the reconstructed box. Handoff accuracy and efficiency have their own evidence.
