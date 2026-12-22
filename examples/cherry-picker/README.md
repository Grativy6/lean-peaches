# The Truthful Cherry-Picker

**Workshop 35 · Christopher D. Pang with Hearthline · 22 December 2026**

[Experiment](index.html) · [Lean proof](CherryPicker.lean) · [Worked example](Demo.lean) · [Replay](#replay) · [All experiments](../index.html)

**When can a reviewer catch selective reporting if every published row is true?**

Christopher D. Pang posed the question. Hearthline (ChatGPT) worked with Chris on the formalization, proofs and examples. This model concerns what the evidence establishes. It makes no finding about any person, system or actual study.

**Try it offline.** [Download the workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/cherry-picker/index.html` in a browser. Choose **Failures mod 2** and flip C and D from two passes to two failures. Try **Failures mod 3** on the same two batches.

## Start with four trials

A reviewer knows A, B, C and D all ran. The report says A passed and B failed. The outcomes of C and D are blank. The published pass rate is 50% in every case.

| C and D | Actual rate | A failure hidden? | Published rate higher? | Full failure count mod 3 |
| --- | ---: | --- | --- | ---: |
| Both pass | 75% | No | No | 1 |
| One of each | 50% | Yes | No | 2 |
| Both fail | 25% | Yes | Yes | 0 |

The reviewer can already see two omissions. Which way did they move the rate? The paper alone cannot say. A separate record with three possible values settles both questions. Even the best two-value record fails somewhere across the allowed reports.

There is a catch in that last sentence. If the person making the record knew the eventual report, one bit could encode either single verdict directly. Here a trusted observer records a summary of all eligible outcomes **before** the subset is chosen. The same record must work for every allowed choice of subset.

## Three questions, three standards of evidence

### 1. What follows from the record?

Choose the permitted histories, the reviewer's observation and the property to test. A perfect detector exists if and only if no two permitted histories give the same observation and opposite verdicts. A single observation warrants a positive finding exactly when it has a possible positive history and no possible negative one. An impossible observation warrants neither verdict.

For a nonempty truthful report on a fixed binary roster without a separate record, a hidden failure is ambiguous exactly when a slot is blank. Strict pass-rate inflation is ambiguous exactly when a slot is blank **and** at least one pass is shown. To see why, complete every blank with a pass, then try every blank as a failure. An all-failure report cannot inflate the rate.

### 2. What must a trusted observer retain?

Assume N ≥ 1 labelled pass/fail trials, all completed and eligible under a fixed rule. The reviewer knows the roster and sees the positions of all blanks. At most k outcomes can be withheld and at least one must be shown. Allow the observer to inspect every labelled outcome and save any deterministic tag before selection. Only the tag alphabet is charged.

**The exact minimum number of tag values for either question alone or both together is**

$$d = \min(k+1,N).$$

The minimum fixed width is the least b with $2^b \ge d$. A one-value tag costs zero bits. Three values cost two bits, which allow a spare fourth value. The uniqueness result below concerns the exact number of values.

**Sufficiency.** Save total failures modulo d. Subtract the visible failure count modulo d. The number of hidden failures is between 0 and d−1, so the remainder is the exact number. Together with N this recovers the original rate. Lean compares fractions by exact cross multiplication.

**Necessity.** Make d batches indexed by i from 0 through d−1. Let the first i trials fail and the rest pass. For any i < j hide exactly the positions where those two batches differ, at most k. At least one pass remains. Both versions publish identical labelled rows. The i version hid only passes. The j version hid only failures, increasing the published rate. Any two of these batches must therefore have different tags. This works against arbitrary tags, even those that use trial IDs. Each pair can use a different report.

**Rigidity.** At exactly d values, every working tag for detecting hidden failures follows the remainder pattern up to a fixed renaming. For inflation alone the same conclusion holds on all batches with at least one pass. The all-failure batch can use any tag because its compatible publications never increase the pass rate.

Here is why IDs cannot help at the minimum. Consider the ordered batches with 0 through N failures for the hidden-failure test, or 0 through N−1 for the inflation test. Each window of d consecutive failure counts exhausts the alphabet. Advancing the window forces the oldest tag to repeat. Swapping two adjacent IDs changes at most one batch in the first window, so its tag is forced by the other d−1. Repeating swaps handles every permutation. Lean proves both directions of the classification.

### 3. Would they have published the trial if it had passed?

Fix one trial and let a background include all conditions held fixed, including any random seed. A stable deterministic rule decides whether to include that trial for each possible outcome. Define a preference for passes as at least one background where the rule withholds failure and publishes success.

* **Proving a positive case.** A feasible record forces a preference exactly when it contains such a matched pair. If none is present, fill every unobserved failure decision with “publish” and every unobserved success decision with “withhold.” This constructs a compatible rule with no such preference.
* **Deciding every possible rule.** A fixed test set can settle the question for all unrestricted rules exactly when it covers both outcomes in every allowed background. If one query is missing, a rule that favors passing can agree with a constant rule everywhere tested.

An accidental exclusion can increase a rate. A biased rule can also leave a particular rate unchanged. The first experiment concerns an actual effect. The second concerns behavior under controlled changes. Neither establishes private intent. In actual studies, eligibility, trust in the independent record, and the ability to replay matched conditions all require their own evidence.

## Replay

With Lean 4.24.0 installed, run these commands from the repository root. The [source list](../../checkpoints/cherry-picker.sources.sha256) covers this chapter. The shell script changes into the directory with its own pinned toolchain.

```sh
sha256sum -c checkpoints/cherry-picker.sources.sha256
sh examples/cherry-picker/check.sh
python3 -B examples/cherry-picker/controls.py
```

The shell script builds a fresh module in a temporary directory, replays the proof declarations over a fresh Std environment using Lean.Replay, audits theorem dependencies, and runs the four-trial example. The script rejects new axioms, unsafe or partial constants and theorem dependencies outside propext, Classical.choice and Quot.sound. The replay uses the same Lean toolchain. Python provides a separate finite check using exact rational arithmetic through N = 8.

From `examples/cherry-picker/`, check only the core proof with `lean CherryPicker.lean`. No Mathlib, network access or Python is needed for this step.

| Look in CherryPicker.lean | What is checked |
| --- | --- |
| detects_iff, impossible_iff, decisive_here_iff | Global and local tests |
| Truth, Valid, Hidden, Inflated | Assumptions and two outcome predicates |
| opposite, works_iff, forced_chain | Identical reports forcing different tags |
| hidden_tags_iff, inflation_tags_iff | Criteria for any failure-count summary |
| missing_exact, hidden_exact, rate_exact | Executable reviewer using the remainder |
| price_iff, both_iff, bits_iff | Exact individual and joint costs |
| optimal_hidden_iff, optimal_rate_iff | All minimum-alphabet tags, including ones sensitive to labels |
| report_hidden_iff, report_rate_iff, omission_can_deflate | What the report alone supports |
| Policy.witness_iff, Policy.coverage_iff | Matched evidence and fixed test coverage |

The finite injection argument adapts the earlier [Missing Peach workshop](../missing-peach/README.md). All necessary proof code is included here. [Demo.lean](Demo.lean) contains the four-trial example and two policies agreeing on the observed decision. [Verification.txt](Verification.txt) records the Lean replay and [Python checks](controls.py). The browser experiment illustrates the four-trial case separately.
