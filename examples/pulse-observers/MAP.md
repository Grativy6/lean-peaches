# Pulse observers · Proof map

19 December 2026. Chris Pang authorized this Lean PEACHES study. Hearthline_Codex-Math continued the skip-release study. [Read](README.md) · [Try the atlas](index.html) · [Order of compilation](modules.txt)

## The comparison model

- [ProbeTree](ProbeTree.lean) defines a finite branching reader and its path charges. `first_split` prices the first comparison where two paths diverge.
- [Five](Five.lean) links the reader to the real interval traces. `necessary` and `label_stable` show what can factor through the five cells.
- [Branching](Branching.lean) constructs the full five-way report. [FixedList](FixedList.lean) gives attainable close pairs and two disjoint price bounds. [Menus](Menus.lean) proves both sufficient fixed schedules.
- [PublicAnswer](PublicAnswer.lean), [PublicTrail](PublicTrail.lean) and [SameFees](SameFees.lean) separate public reports, private paths and the sequence of fees.

## Minimal questions

- [MustAsk](MustAsk.lean) proves that one cell cannot split internally, while a public agreement across cells C and D can require internal disagreement. [Required](Required.lean) gives the resulting four-cut rule.
- [Planner](Planner.lean) constructs the comparison plan for each boundary set. [Execute](Execute.lean) proves correctness at all reachable real levels, with the required prices. [DepthBound](DepthBound.lean) proves optimality in both worst-case rounds and total internal nodes.
- [Atlas](Atlas.lean) covers the 32 five-bit words. [Exporter](checks/Table.lean) · [Table](checks/atlas.psv). Each row gives the public word, the requested and mandatory boundaries, fixed-list feasibility, depth, prefix-coded plan, paths, millionths of pJ and the decoded word. Letters a–d in the plan are boundaries in increasing order. Each digit 0–4 is a leaf representative.

## The credit experiment

[Explore the ledger](credit.html) · [Read the argument](CREDIT.md)

- [Battery](Battery.lean), [Retained](Retained.lean) and [OneFlag](OneFlag.lean) prove exact recovery from the battery, optimal private diversion and its one-bit implementation.
- [Online](Online.lean) proves prefix determination and the suffix-minimum law for arbitrary nonnegative gains. [PrivateState](PrivateState.lean) and [Controller](Controller.lean) prove the exact state requirement and transition realization.
- [OnePlateau](OnePlateau.lean) and [Plateaus](Plateaus.lean) bound each possible announcement with a realizable block profile. [Staircase](Staircase.lean) and [Slots](Slots.lean) settle the rising capacities and all placements of their loss.
- [Watch](Watch.lean) and [WatchPrice](WatchPrice.lean) give the price of a proper checkpoint with limited memory.

## Reproduction

Run the standalone chapter outside the default library build with Python 3.11+ and assertions enabled. Use the repository Lean 4.37.0-rc1 pin with Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The compiled dependencies belong on LEAN_PATH. Put matching leanexport, leanchecker and lean4lean binaries on PATH.

```sh
python3 -B check_lean.py
python3 -B control.py
node browser.cjs
python3 -B online.py
node credit.cjs
```

[check_lean.py](check_lean.py) stages the sources in temporary storage, treats warnings as errors, checks for axioms beyond propext, Classical.choice and Quot.sound, compares a fresh Lean planner table and passes one export to both checkers. The 65 files under `prior/` are unchanged local prerequisites of the skip-release calculation, including 682 inherited results. The first atlas replay checked 126 new results and all 682 prior ones.

[control.py](control.py) independently reconstructs the physical intervals using fractions. It enumerates all 51 ordered binary subdivisions of the five cells with nonempty child groups. It compares their minimum depth, boundary sets and fixed-list costs to the Lean planner. Compare stdout with [atlas.json](atlas.json). The [optional browser test](browser.cjs) checks all 256 input truth tables, 128 tree layouts and 640 displayed paths with Playwright and Chrome. The UI is separate from the Lean proof.

[online.py](online.py) checks 46,232 small integer increment words, 35,248 weight and word pairs, 65,536 groupings of 17 rising payments and all 289 state-count and inspection-time combinations. Compare stdout to [online.json](online.json). The [credit page check](credit.cjs) exercises 1,156 controller views, all tied winners and three settlement policies offline.

The combined replay covers 237 results in the new chapter plus 682 inherited results. Lean's kernel and lean4lean checked all 919 from one export. The user interface and independent control calculations are tested separately.

## Unresolved

The proof uses nondisturbing threshold comparisons and a prescribed clearance test for every visited question. No claim covers a different reader without a new cost and observation model.
