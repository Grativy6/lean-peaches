# The ordinary RH core, replayed from source

Two cold builds on Dust reached `CleanPeaches.riemannHypothesis : _root_.RiemannHypothesis`. The second started with an empty project build directory inside a Linux filesystem, process and network namespace. It could read the published mathematical source, the pinned compiler and the declared independent libraries. Dust’s home directory and the original community checkout were outside its filesystem. An anonymous download of the public revision matched every one of the 873 distributed files. [Frozen release](https://github.com/Grativy6/lean-peaches/tree/fabf3fcb9249802a902f8409a716dc897e7ad556) · [Human walk-through](THE-RH-ROUTE.md) · [Replay measurements](../../replays/ordinary-rh.json)

The external client reported `propext`, `Classical.choice` and `Quot.sound`. The stored proof reached the original signed-row implication in 23 edges and the return test in 26. Lean’s kernel compared the declared types of all 980,479 imported constants with the Mathlib RH proposition. The sole match was the CLEAN PEACHES endpoint. This test covers definitional equality. The actual one-sided prime theorem and its supporting mathematics are identified in the source and proof paths. Both builds used the same Lean version. [Dependency walk](../../checks/ordinary-rh.paths.json) · [Type comparison code](../../checks/EndpointTypes.lean)

The second build took 1623 seconds through its client and proof-path check, using cached declared libraries and two Lean threads. A final pass checked the public source manifest and the entire type comparison. During the second build we corrected two imports in an auxiliary reader client, one qualified lookup name and the accompanying audit material. The mathematical proof modules were identical throughout. The private package overlay also needed the declared Tau Ceti repository’s own Git object metadata to inspect its source state. All ten declared dependency checkouts matched their pins at the final check.

## Two imports, measured both ways

The full release contains 797 community support modules. Following local declaration types, values and Lean’s stored constant links from the RH proof reached declarations in 796 of them. The remaining one, `Statements`, defines reference statement names and imports the Mathlib umbrella module. The terminal reduction also imports a reflection library used by the original general endpoint. We compiled the receiving module, the ordinary prime endpoint, the root and its client in each of the four configurations.

| Terminal imports removed | Loaded modules | Loaded declarations |
| --- | ---: | ---: |
| Neither | 15,763 | 980,479 |
| Statements | 12,805 | 832,715 |
| ZeroReflection | 15,762 | 980,470 |
| Both | 12,804 | 832,706 |

Removing both imports took **2,959 modules and 147,773 declarations** out of the loaded environment. The client still returned the same three axioms, the five lower proof paths survived, and a second type scan found one exact RH endpoint. The counts describe the imported environment. A timing comparison for fresh readers would require its own experiment.

To try the cut in a separate checkout of this version, use

    git apply replays/terminal-imports.patch
    lake build CleanPeaches
    lake env lean -DwarningAsError=true Client.lean
    lake env lean --run RootPath.lean
    lake env lean --run replays/ImportedSize.lean

The two-line change is supplied as an experiment. The source subject `309f0e7feb824732db0be5a5b0714ee4d2317a055f18a2adcef51675938c794f` still identifies the frozen full release. [Patch](../../replays/terminal-imports.patch) · [Full release client](../../Client.lean)
