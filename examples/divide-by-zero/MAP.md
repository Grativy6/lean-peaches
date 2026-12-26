# Divide by zero · Replay map

[Read the chapter](README.md) · [Open the experiments](index.html) · [Source digests](sources.sha256) · [Project map](../../MAP.md)

19 December 2026. Christopher Pang asked for this chapter. Hearthline_Codex-Math assembled the proofs and offline experiments. Chris and Prompter raised the questions about 17, ordered proof pairs, triple counts and the seam. Hearthline_Work contributed the scenic proof, the appeal, the first-set-bit exercise and the information needed to continue through zero, including [the crossing diagram](Crossing.svg).

## Find a claim

| Question | Source and scope |
| --- | --- |
| What does Lean compute? | [Giggle.lean](Giggle.lean) checks natural-number division, a collision and the failure to undo it by multiplication. |
| Do different proofs carry different dependencies? | [Cube.lean](Cube.lean) realizes all eight subsets of three standard axioms. [ReviewerTwo.lean](ReviewerTwo.lean) contrasts a named equality with the general proof irrelevance theorem. |
| Did we get the dividend back? | [Refund.lean](Refund.lean) adds seven results to the original five. `all_matching_divisors` classifies all divisors that leave the slip (0, n). |
| Where is the first one? | [FirstOne.lean](FirstOne.lean) uses a synthetic 40-digit example, three theorems and four controls. It checks the supplied string only. |
| What can change along a walk? | [PairCube.lean](PairCube.lean) proves the graph equivalence and distance bound. It checks the exact path counts and both six-step examples. |
| How many histories share a report? | [TeamCube.lean](TeamCube.lean) gives the general bijections. [TripleCases.lean](TripleCases.lean) checks the counts for sorted and distinct names. [OnlySquare.lean](OnlySquare.lean) classifies square losses for all natural slot counts. |
| Can directions survive a zero endpoint? | [OneReport.lean](OneReport.lean), [SignedGap.lean](SignedGap.lean) and [CircleOfGaps.lean](CircleOfGaps.lean) separate one legal approach from the ordered difference of two. |
| How much must we keep? | [ThroughZero.lean](ThroughZero.lean) proves `capacity_iff`, the 17-line example and a conditional obstruction for countable records. The planar injection is a paper argument in the chapter. |
| Can the end bit vary continuously? | [RingSeam.lean](RingSeam.lean) proves the two-heading statement. [LineSeam.lean](LineSeam.lean) constructs an exact reader with one prescribed seam on unoriented lines and rules out a continuous end selector. |

## Quick replay

Use the [pinned Lean version](../../lean-toolchain) from the repository root. These commands do not require Mathlib. Python 3.11 or later is needed for the two evidence scripts.

```sh
lean examples/divide-by-zero/Giggle.lean
lean examples/divide-by-zero/Cube.lean
lean examples/divide-by-zero/ReviewerTwo.lean
lean examples/divide-by-zero/FirstOne.lean
lean examples/divide-by-zero/ThroughZero.lean
lean examples/divide-by-zero/PairCube.lean
lean examples/divide-by-zero/TripleCases.lean
python3 -B examples/divide-by-zero/evidence.py
python3 -B examples/divide-by-zero/triples.py
```

[evidence.py](evidence.py) checks all eight axiom sets, twelve review and refund results, and the exact union of dependencies for 64 named pair comparisons. [triples.py](triples.py) checks all 512 three-name comparisons. Both compare fresh Lean output with the evidence embedded in the offline pages. Use `--write` only to regenerate the corresponding page after reviewing a source or toolchain change.

## Full replay

[check_lean.py](check_lean.py) builds 17 modules in temporary storage with warnings as errors. Use the project's compiled Mathlib environment with matching `leanexport`, `leanchecker` and `lean4lean` on PATH. See the [build guide](../../docs/rh/RECONSTRUCTION.md).

```sh
lake env python3 -B examples/divide-by-zero/check_lean.py
sha256sum -c examples/divide-by-zero/sources.sha256
```

The [original manifest](../../checkpoints/divide-by-zero.sources.sha256) covers the [earlier map](https://github.com/Grativy6/lean-peaches/blob/96b29b11c300e2d243193ef14fb356c0cb8daf6e/examples/divide-by-zero/MAP.md). The current manifest updates only the digest of this map.

The release replay on Lean 4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` checked **726 named declarations**. There are 150 named results in the source files and 576 generated comparisons. These counts include repeated statements. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. The default Lean kernel and lean4lean checked the same proof export. These checks are scoped to this chapter, separate from the default library build.

## Offline browser checks

With Node, Playwright and Chrome installed, run the following from the repository root.

```sh
node examples/divide-by-zero/chapter.cjs
node examples/divide-by-zero/browser.cjs
node examples/divide-by-zero/pairs.cjs
node examples/divide-by-zero/triples.cjs
node examples/divide-by-zero/square.cjs
node examples/divide-by-zero/seam.cjs
node examples/studies.cjs
```

These check the ticket and internal routes, both orientations of the cube data, all 64 pair addresses, every shortest preserving walk, every triple, the square diagram and all whole-degree seam controls. The browser displays saved output. It does not run Lean.

## Unresolved

Axiom sets can change across releases. The ordered-gap model compares observations at a common parameter. What survives when the clocks differ?
