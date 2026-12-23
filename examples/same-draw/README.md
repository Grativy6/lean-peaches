# The Same Draw

**Workshop 47 · Christopher D. Pang with Hearthline · 22 December 2026**

[Experiment](index.html) · [Lean proof](TheSameDraw.lean) · [Replay](#replay) · [All experiments](../index.html)

> I kept the draw fixed. The answer stayed the same. Did the odds stay the same too?

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/same-draw/index.html`. The hundred numbered cells show what would happen under two different rules. The reader sees only the tests you mark.

1. Leave the two thresholds at 60 and 80. Draw 42 gives A twice. Choose **Try 70 alone**. The very same two rules now give B and A.
2. Choose **Test 59 and 60**. The reference answers A and B. Which other threshold could do both?
3. Choose **All except 70**. You can still identify 60 perfectly. Yet 70 and 71 agree everywhere you looked. Click 70 to close that last gap.
4. Move the reference to zero or 100 and choose the boundary test again. One mark now suffices.

## Why the edge matters

Fix a prefix and a positive number N of equally likely draws numbered from 0 to N − 1. A threshold p between 0 and N gives A when d < p and B otherwise. Choose the same draw d for each run. A test set here is a set of draws the reader can deliberately select. Only the reply at each chosen draw is observed. The thresholds on screen let the experimenter check the reader's conclusions.

Two thresholds p and q disagree exactly on the draws from the smaller threshold up to, but excluding, the larger. The 60 and 80 example changes 20 out of 100 answers. Observing any one of those 20 distinguishes this particular pair.

| Task | Necessary and sufficient tests |
| --- | --- |
| Distinguish two given distinct thresholds | At least one draw in their disagreement interval |
| Detect every change to a known interior p | Both p − 1 and p |
| Detect every change to 0 or N | Draw 0 or N − 1 respectively |
| Distinguish every pair with one set fixed before either threshold is known | All N draws |

Why those two tests? The nearest smaller alternative differs only at p − 1. The nearest larger one differs only at p. Every more distant alternative disagrees on at least one of the same draws. For a universal fixed test, skipping any d leaves the adjacent pair d and d + 1 indistinguishable. The formal statement also covers N = 0, where there is just one threshold and no valid draw.

These are claims about a binary threshold model with controllable draws. Random sampling and choosing later tests adaptively are separate questions.

## Which claim did the evidence earn?

[Chain or Cut](../chain-or-cut/README.md) asks whether a record settles the route by which an answer was reached. Here a replay can miss a change in odds. Even if the odds change, identifying a cause would require knowing what else changed between the runs.

The final example in the proof gives a second reason for caution. If either of two sources suffices, removing one can leave the answer unchanged while the other is present. Without the second, that very same removal matters.

## Replay

Use Lean 4.24.0 and Python 3.8 or later. From the repository root run

```sh
sha256sum -c checkpoints/same-draw.sources.sha256
sh examples/same-draw/check.sh
python3 -B examples/same-draw/controls.py --details
```

The [six public theorems](TheSameDraw.lean) are `flip_iff`, `same_word_different_odds`, `boundary_iff`, `universal_iff`, `sixty` and `redundant_source` in namespace `TheSameDraw`. The [script](check.sh) treats warnings as errors and [replays](Audit.lean) the declarations over fresh imports with the same Lean kernel. The [audit output](Verification.txt) includes private and generated lemmas.

The [independent Python check](controls.py) enumerates all 8,191 choices of test sets across N = 0 through 12. At N = 100 it tries every set of up to two draws for the known threshold 60. Exactly one of 5,051 sets succeeds. The final command prints the counts for each size.
