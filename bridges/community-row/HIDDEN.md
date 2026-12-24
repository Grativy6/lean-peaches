# Seven simplifier rules that two searches missed

[Back to the row](README.md) · [Chain or Cut · #025](../../peachedex/guide/025.md) · [Free to Open · #151](../../peachedex/guide/151.md)

**Can a proof need a rule that disappears from the finished term?** In seven cases below, disabling a single automatic rewrite made a previously successful proof fail. Restoring it made that proof compile again. The declarations themselves stayed in place.

[Run all seven](#run-all-seven) · [Test script](hidden.py) · [Recorded results](hidden-results.txt) · [Discussion on #11857](https://github.com/leanprover-community/riemann-hypothesis/issues/11857)

## Try one line

On [the pinned community edition](https://github.com/leanprover-community/riemann-hypothesis/tree/cd181234705059a5719c24808d66945e79a23cab), [`New.valRingCp.algebraMap_apply`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/General/Algebra/AdicCompletion.lean#L136-L138) is a reflexive equality registered as a simplification rule. No local declaration body, type or recorded structural field loaded by `Main` named it as a dependency. The captured editor indexes across `src/` showed no explicit uses either.

In a disposable copy of [AxTheorem.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/PadicHodge/PeriodRings/AxTheorem.lean#L174-L182) insert this line immediately before the docstring on line 174.

```lean
attribute [-simp] New.valRingCp.algebraMap_apply
```

In a built scratch checkout, run `lake env lean src/Lib/PadicHodge/PeriodRings/AxTheorem.lean` on the original, the variant, and the restored file.

| Original | Rule disabled | Restored |
| --- | --- | --- |
| Pass | The last `simpa` at original line 182 reports a type mismatch | Pass |

The equality remains true. The simplifier uses the registered direction to expose the norm comparison. Once the proof is complete the two expressions can agree by computation without a reference to the named equality.

## Run all seven

Use a clean [community checkout at cd18123](https://github.com/leanprover-community/riemann-hypothesis/tree/cd181234705059a5719c24808d66945e79a23cab) after `lake exe cache get` and `lake build`. From this directory in Lean PEACHES, run the following with Python 3.11 or later on Linux.

```sh
rh=/path/to/built/community-checkout
python3 hidden.py "$rh" --case 4
python3 hidden.py "$rh" --inventory
```

The first command runs the cross-file example. The second checks the two counts and all seven interventions. For just the seven compile tests, leave out `--inventory`. Each variant runs in a new Lean process from a temporary source copy. No community files are edited. The table links to the original lines, before the one-line insertion in case 4.

| Case | Automatic rewrite | Where the proof first fails |
| ---: | --- | --- |
| 1 | [`New.intGL.toMatrix_apply`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/General/Groups/CongruenceSubgroups.lean#L236) | [Preserve the identity matrix · L244](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/General/Groups/CongruenceSubgroups.lean#L244) |
| 2 | [`New.DiscreteUnits.val_ofBase`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/ClassField/GaloisCohomology/KummerCyclicClasses.lean#L100) | [Identify the norm · L743](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/ClassField/GaloisCohomology/KummerCyclicClasses.lean#L743) |
| 3 | [`New.Heisenberg.IsVacuum.zero_apply`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/Weil/Construction/HeisenbergModel.lean#L353) | [Evaluate the zero vector · L545](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/Weil/Construction/HeisenbergModel.lean#L545) |
| 4 | [`New.valRingCp.algebraMap_apply`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/General/Algebra/AdicCompletion.lean#L138) | [Localize the valuation ring · L182](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/PadicHodge/PeriodRings/AxTheorem.lean#L182) |
| 5 | [`New.QuadField.coe_betaK`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean#L274) | [Conjugate an algebraic integer · L279](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean#L279) |
| 6 | [`New.Lift.FrobGroup.snd_phi`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/PadicHodge/ArtinSchreierSequence.lean#L355) | [Simplify the Frobenius action · L432](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/PadicHodge/ArtinSchreierSequence.lean#L432) |
| 7 | [`New.Lift.FrobGroup.snd_inr`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/PadicHodge/ArtinSchreierSequence.lean#L351) | [Simplify the group action · L512](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Lib/PadicHodge/ArtinSchreierSequence.lean#L512) |

In the six same-file cases, the script blanks only the `@[simp]` line. In case 4 it disables the imported rule in the consumer. It checks the first error's location and kind and requires both the original and restored files to compile. An unrelated failure cannot pass just by returning a nonzero exit code.

## What the two zeros count

* [Hidden.lean](Hidden.lean) loads `Main` with private bodies and checks direct constant references among 59,371 resolved declarations belonging to this project's modules. No other local declaration refers to any of these seven names. It separately walks body references from each of the five public theorems. Each walk reaches all seven **consumers**.
* [hidden.py](hidden.py) reads the Lean editor indexes for all 818 tracked source modules under `src`. They record zero explicit uses of those seven names. The test checks the editor index, not every possible mechanism by which Lean can use a rule.

The seven cases were selected after a broader removal trial. Other implicit dependencies may exist. These interventions test the current tactic scripts under this toolchain. They give no reason to doubt the mathematical statements or rule out a different proof.

This is the [Peachédex path question](../../peachedex/audit/README.md) with a different set of arrows. A path through the stored proof and a dependency during elaboration are different claims. A useful cleanup test is to disable a candidate registration in isolation and rebuild its consumers.
