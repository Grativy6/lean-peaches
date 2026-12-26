# One test, two names · proof map

[Study guide](README.md) · [Interactive example](index.html) · [Lean](lean/RunNames.lean) · [Rocq](rocq/RunNames.v)

## Human notes

December 25, 2026 · Prepared by Hearthline for Chris Pang’s request for a paired proof, a challenge to the PEAR method and a transaction example. This edition is local. It does not change the published checkers.

## Find the promise

[Shared terms](common/RunNames.terms) and the [two primitive vocabularies](common/Vocabulary.txt) are separate. A law PairCostLaw is named pair_cost_law in both source files. In the decision table 0 means open, 1 means no or shared and 2 means yes or distinct, according to the field. Reuse is the positive answer to “same execution?” and the negative answer to “second matching execution?”

| Laws | What to inspect |
| --- | --- |
| PairLaw, PairCostLaw, SideExampleLaw, CopyLaw | A fixed question with two histories needs two distinguishable messages. A postprocessor cannot split one message into two correct answers. |
| EvidenceLaw, CatchLaw, AlwaysLaw, AliasLaw | Exact raw equality, no false splits, the useless always-duplicate shortcut, and the two-name example. |
| RecoverLaw, RecognizeLaw | When a finite alias table can recover run identity or answer all equality questions, including repeated comparisons. |
| RefinementLaw, BinaryLaw | Arbitrary finite observation tables. Recovery is possible precisely when equal visible and extra inputs have equal required answers. With binary truth one supplemental bit always suffices if it can be supplied truthfully. |
| LabelLaw, CapacityLaw, BitsLaw, SeventeenLaw, StatusLaw | Reusable labels for all pairs need one address per execution. The three message statuses need three symbols. |
| CountLaw, ReuseLaw, OpenLaw, BoundLaw, FalseSplitLaw | Positive and negative cases for the stricter comparison. A false input can defeat the check. |
| RadixLaw, SixLaw | A definition-level guard. The first width has capacity one. Every successor doubles it. Six bits yield 64. |

## The earlier reader

Lean imports [TwoReadings](lean/pinned/TwoReadings.lean) byte for byte from the [original study](https://github.com/Grativy6/lean-peaches/blob/835f45938f59551a04b981814b041ce8d55d1506/examples/two-readings/TwoReadings.lean). See prior_rule, keep_the_old_no and no_gain_from_matching_views. This is a new paired extension of the declared-source question in [Peachédex 001](https://github.com/Grativy6/lean-peaches/blob/835f45938f59551a04b981814b041ce8d55d1506/peachedex/guide/001.md). That entry is a demonstration. There is no claim that its entire software stack, signature check or human interpretation was translated.

The unchanged [Python reader](example/corroboration.py) and [helpers](example/gaps.py) come from [CLEAN PEACHES](https://github.com/Grativy6/clean-peaches/tree/cea55d660aed0c91804b0134bab127390b1b80aa) under the included [license](example/LICENSE). The unchanged [JavaScript reader](example/js/check.js) is the local 0.1.0 graph implementation, also embedded in the page under its [license](example/js/LICENSE). The [original synthetic statement](example/proposal.json) and [six variants](example/branchline-cases.json) come from the Branchline example. This study addresses only the second-source question. The [adapter](example/run_identity.py) checks each supplied scope by direct value comparison. [Receipt replay](example/replay.py) accepts the synthetic format only.

## What the checkers caught

In an [earlier controlled test](results/Before.txt) only Rocq’s capacity at six bits was changed from 64 to 32. Both provers accepted their respective statements, including the same 36 shared definition bodies. Those statements referred to a primitive whose meaning was free to differ. No inconsistency of either logic followed.

[Recreate the drift](drift.py) · [Reduction and repair](results/Drift.txt).

This edition preserves a reference vocabulary, extends the contract with doubling and six-bit checks, and tests actual closed computations. [Verification](results/Verification.txt) includes all 24 shared laws, 28 new Lean results, 11 earlier Lean results and 26 Rocq proofs. The Lean readers inspect the same export. Rocq uses a separate proof and rocqchk. Both reject the same six challenges. The [verifier](verify.py) pins the original source, checks shared definition bodies and their normalized declared types, and audits the result inventories. A vocabulary match says the wording has not drifted relative to this edition. It does not prove that two logics are equivalent or that the original wording was sufficient.

[Checks](results/Checks.txt) · [Code](check.py). All 7,380 ternary run/tag assignments on 1–4 positions, 4,680 binary refinements against all two-input Boolean decoders, six prior graph cases, scope mismatches, conflicts and a false accepted split. Both provers also checked 24 closed verdicts and all capacities through 20 bits. [Browser controls](results/Browser.txt) cover ten scenarios, export, a changed revision, withdrawal, prior receipts and the case where truthful and misleading comparisons produce identical records.

## Unresolved

Whether a supplied comparison is grounded in a real register is external. The example cannot police the person providing its own evidence. Independent reviewers can challenge the record and the interpretation before the parties act.
