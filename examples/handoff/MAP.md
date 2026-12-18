# Measurements and handoffs · Proof map

[Read the chapter](README.md) · [Study hashes](../../checkpoints/which-question.sources.sha256) · [Return to the gallery](../index.html)

18 December 2026. Christopher Pang authorized this public mathematical edition. Hearthline combined the constructions and checks from two workshop treatments. They share definitions and a kernel. “Porch” and “Dust” distinguish the comparison designs. The public studies include the mathematical sources and synthetic data only.

## Replay

This folder has an isolated **Lean 4.19.0** environment with Mathlib v4.19.0. Use these commands from this folder. They leave the parent project’s toolchain and default build unchanged. Skip the first two commands if you already have the compiled dependencies on LEAN_PATH.

```sh
lake update
lake exe cache get
lake env python3 -B replay.py
```

Use Python 3.11 or later. The [driver](replay.py) compiles 18 proof modules with warnings treated as errors. It replays their declarations in the same Lean kernel and verifies the list of **265 named theorems** against the source. Counts can overlap in subject matter. The original Diagonal driver explicitly counts and skips unsafe compiler helpers during replay. Its mathematical declarations are checked. The remaining drivers reject unsafe or partial declarations and new axioms. See the driver sources for the scope of each check.

| Study | Main files | What to look for |
| --- | --- | --- |
| Hidden geometry | [HistorySimplex](HistorySimplex.lean), [Diagonal](Diagonal.lean), [HiddenSimplex](HiddenSimplex.lean) | The count of allocation histories and their distances. |
| Equal pair sums and beyond | [PairSums](PairSums.lean), [PairStretch](PairStretch.lean), [Comparison](Comparison.lean) | Regularity in both directions. The 100-fold stretch. The comparison of one positive layer with every report. |
| Known erasure | [GeometricParity](GeometricParity.lean) | A six-parameter family of real configurations and the seven-reading optimum. |
| Wrong value | [OneLie](OneLie.lean), [EightReadings](EightReadings.lean), [EightGeometry](EightGeometry.lean), [EightMinimum](EightMinimum.lean), [PairBudget](PairBudget.lean) | Three designs and a common decoder specification. The one-pair and two-pair boundary. |
| Mixed losses | [MixedRecovery](MixedRecovery.lean) | The rank criterion, exact measurement count with sufficient budget and a finite obstruction for a fixed report. |
| Missing question | [Question](Question.lean), [TwoStories](TwoStories.lean), [Tags](Tags.lean), [QuestionCost](QuestionCost.lean), [Separated](Separated.lean) | Actual rival sources, decision test, matching upper and lower bounds, and the special case of guaranteed separation. |

## Exact examples

The following programs use only the Python standard library. Leave assertions enabled.

```sh
python3 -B check_parity.py
python3 -B check_one_lie.py
python3 -B check_eight.py
python3 -B check_mixed.py
python3 -B check_questions.py
```

The [mixed example](check_mixed.py) verifies all 38,760 six-row determinants for twenty particular readings. It checks the recovery against 13,530 direct distances. The [question control](check_questions.py) calls both decoders, checks the 4,422 settled comparisons in the rival-repair case and exercises the tag codes. The finite programs complement the general proofs. Run `node browser.cjs` with Chrome and Playwright for the optional eight-reading interface test.

## Unresolved

A 17-mark experiment with one net mark allows 20 fixed probes with every six independent. The matching largest possible family at this budget is open in this study. The arbitrary-budget minimum is separate.
