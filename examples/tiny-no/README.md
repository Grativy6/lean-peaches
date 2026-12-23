# A lot of future on a tiny no

**Workshop 46 · Christopher D. Pang with Hearthline · 22 December 2026**

[Experiment](index.html) · [Lean proof](TinyNo.lean) · [Replay](#reproduce-the-checks) · [All experiments](../index.html)

> “No, that was a pause.”

What did the speaker just settle? The listener can withdraw the reading “you finished.” The speaker might still welcome a hint or want another moment to think. Both are compatible with that correction.

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/tiny-no/index.html`. Click **Undo the no** and apply it again. Pick **Only on turn 4** and move the slider from three turns to five. On turn five the replies agree again. The two transcripts remember where they parted ways.

## Three questions about the same correction

- **Mechanical.** What exactly did the correction exclude? Here it removes one previously live reading.
- **Abstract.** What can we tell from the distinctions we chose to keep? A ledger of possible plans still says “A or B.” A ledger of which plan leads now gives a different answer.
- **Atomic promotion.** What can enter the ledger together? A declared verifier has to accept every duty for the specific record. In this model every rejected or unresolved duty remains visible. The record can be admitted and still fall outside the current topic.

The source distinction comes from Christopher D. Pang's [CHARTER §14.2](https://doi.org/10.5281/zenodo.22288471) and [FRONT §1.3](https://github.com/Grativy6/PAL-Lean-Audit/blob/421a01dff3bc001271205942cf6a140dfdc8bdce/projects/FRONT/Publication/FRONT_v1.0.md#L61-L67). [FRONT §5.2](https://github.com/Grativy6/PAL-Lean-Audit/blob/421a01dff3bc001271205942cf6a140dfdc8bdce/projects/FRONT/Publication/FRONT_v1.0.md#L311) illustrates the difference. An already established exclusion can have many consequences through supplied links. Reuse gives no additional independent witness. An observation that eliminates a previously live reading and a derivation that makes an existing consequence explicit are different operations.

The Lean model implements the all-or-open review rule for a supplied record, verifier and finite list of duties. The caller is responsible for supplying the right fields and duties. An empty list passes vacuously. A passing check alone gives no assurance that a verifier was well chosen. A separate scope test controls reuse. The interface uses the same topic choice for every prefix. Lean allows scope to depend on the prefix.

## Three different measures of small

### 1. How little must be excluded?

Fix the live readings and a map from each reading to the answer it supports. Call a cut meaningful for **possibility** if it leaves a survivor and removes at least one previously possible answer.

Every inclusion-minimal such cut removes exactly the live readings supporting a single answer, with another answer left over. To see why, pick a lost answer. Each of its readings must be gone, and removing those readings alone suffices. Conversely, putting any one of them back revives that answer. A single deletion does this only for a last representative. With only one possible answer, no cut meets the survival condition.

A proposed positive conclusion follows after a consistent cut exactly when every live counterexample to it has been removed. The correction in the demo falls short of logically proving that the speaker wants space.

### 2. How little weight can change a decision?

Let A and B start with integer weights a and b. Remove x from A and y from B within their available totals. A strict lead for A turns into a strict lead for B exactly when

    0 < a − b < x − y.

Two units are enough and necessary for the smallest strict reversal. One can suffice if a tie may decide. For any positive integer k, start A with two readings weighted 2 and k, and B with one weighted k + 1. Withdraw only the first reading.

| Stage | A | B | Leader |
|---|---:|---:|---|
| Before | k + 2 | k + 1 | A by one |
| After | k | k + 1 | B by one |

The fraction removed is 2/(2k + 3), strictly below 1/k. There is **no smallest positive fraction** that can flip a sufficiently close decision across this family. For a fixed starting lead the strict inequality above gives the threshold.

There is also a sharp stability bound. If s > 0 units survive and r are removed, the normalized weight of any fixed event changes by at most r/(s + r). The event consisting of the withdrawn readings attains it. Lean checks the inequality after clearing denominators. A small change in support can still change the winner.

### 3. How much of the future can change?

The two plans already specify allowed replies for each future message sequence. The record switches which plan wins in the close example. A reply differs exactly when all duties pass, the record applies there, and the plans disagree there. If an action is forbidden, neither plan can supply it. For the construction with arbitrary patterns of disagreement, both Boolean replies are allowed everywhere. The plans carry the pattern in advance.

When each turn offers two possible messages, there are 2^d complete threads of length d and 2^(d+1) − 2 nonempty message prefixes through that depth. At depth 12 this gives 4,096 threads and **8,190** possible reply positions. One realized thread visits only 12. These are matched inputs in two histories. Predictions of the user's response to a changed answer lie outside the experiment.

For replay of two fixed histories with known plans, zero extra bits suffice exactly when every possible reply agrees. Otherwise two distinguishable marks are necessary and one bit suffices. This measures the selector alone. Storing arbitrary corrections, producing their content and maintaining an audit record are separate costs.

## How long could it hide?

For a single deterministic listener with n states, if two starting states can ever produce a different reply to the same inputs, some script of at most n − 1 messages reveals it. Each further strict refinement of the partition of states into indistinguishable groups needs another group. Once refinement stops, it cannot restart. A countdown reaches the bound for every n ≥ 2. Testing one long conversation can miss the revealing script.

In the five-state example the initial states count down from 3 and 4. Both answer false until one reaches zero. Their fourth replies differ. They then agree forever. The Python control uses an equivalent single pulse timed by a countdown from 4 versus a resting state.

## Find the proofs

All names below live in `TinyNo`. The source uses only Lean's standard library.

| Question | Theorem names |
|---|---|
| Last support and minimal cuts | `Evidence.last_support`, `single_iff`, `minimal_iff`, `factors_iff` |
| Review, residual and positive conclusion | `Admission.admitted_iff`, `open_iff`, `retained_iff`, `remedy_iff` |
| Decision threshold and normalized bound | `Choice.strict_flip`, `strict_minimum`, `sharp_minima`, `fraction_bound`, `fraction_sharp` |
| One correction and two allowed replies | `Choice.fine_only`, `tiny_strict_change`, `stays_permitted`, `arbitrary_reach` |
| Exact change and replay conditions | `Continuity.changed_iff`, `scoped_replay_iff`, `zero_or_one` |
| Future tree | `Continuity.whole_tree`, `through_twelve` |
| First observable difference | `Delay.finite_witness_iff`, `all_future_iff`, `sharp` |

## Reproduce the checks

Use Lean 4.24.0 and Python 3.8 or later. From the repository root run

```sh
sha256sum -c checkpoints/tiny-no.sources.sha256
sh examples/tiny-no/check.sh
python3 -B examples/tiny-no/controls.py --details
```

The first command checks the files. The second builds the proof with warnings treated as errors, replays its safe declarations over a fresh Init and Std environment with the same Lean kernel, checks theorem dependencies and runs the finite controls. The last command adds histograms and examples. See [Verification.txt](Verification.txt) for the recorded run. The proof file has 35 public theorem statements. The audit count also includes generated lemmas and private helpers. Only standard Lean axioms are allowed.

The [Python checks](controls.py) independently enumerate 51,012 small deterministic machines, 164,800 pairs of distinct states and 313,632 admissible changes in integer votes. They also check the binary tree and countdown examples. The HTML is an illustration. No deployed AI's internal weights, memory or behavior were measured.
