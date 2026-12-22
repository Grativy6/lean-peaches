# The Lawmarker

**Workshop 37 · Christopher D. Pang with Hearthline · 22 December 2026**

[Experiment](index.html) · [Lean proof](Lawmarker.lean) · [Replay](#replay) · [All experiments](../index.html)

**Can you catch someone who never crosses the line because they keep moving it?**

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/lawmarker/index.html` in a browser. You can also save the [single HTML file](index.html) and play offline. Press **Reset**, leave Day 3 selected and change only the Day 3 writer from **Other** to **Applicant**.

| Version | Original | Day 1 | Day 2 | Day 3 |
| --- | ---: | ---: | ---: | ---: |
| Cap | 5 | 6 | 7 | 8 |
| Would action 7 pass? | No | No | Yes | Yes |
| Writers in the first history | — | Other | Applicant | Other |
| Writers in the second history | — | Other | Applicant | Applicant |

The applicant wrote the edit that let 7 through in both histories. Remove all their edits. The first history ends at 8 and still allows 7. The second ends at 6 and rejects it. The crucial author wrote an edit that left the verdict for 7 unchanged.

## What counts as catching it?

Choose a yes-or-no question, the possible histories and what reaches the auditor. Theorem `Lawmarker.audit_iff` says an exact auditor exists **if and only if any two possible histories with the same report agree on the answer**.

If even one pair disagrees, an auditor receiving that report must give the same answer to both and will get one wrong. Conversely, flag any report that can come from a yes history. Agreement makes that flag exact on possible reports. This is a logical existence result. It gives no general runtime bound.

[The Truthful Cherry-Picker](../cherry-picker/README.md) asks what selected results leave out. [The Returning Witness](../returning-witness/README.md) follows a report back to its source. Here the record can include every decision and still leave out who wrote the rule.

### 1. Did an action benefit?

Keep the meaning of an action fixed. Version 0 is a chosen reference. An action benefits if it passes the live rule and fails the reference rule. If every action is known to have passed, just test those same actions against the reference (`all_green_iff`).

In **Slow drift** the actions are 5, 6, 7. Each passes both its live cap and the previous cap. Yet 6 and 7 fail the original cap of 5. The theorem `staircase` gives an arbitrarily long example.

For a single action that failed originally, a benefit is equivalent to a unique last switch from rejection to permission after which it stayed permitted through the decision (`benefit_iff`). A temporary restriction followed by restoration explains why the initial refusal matters. Try **Reversal** to see why the first approval may be too early.

### 2. Which measurements would expose it?

Suppose each later cap can independently take any integer value from 0 to N. An action x passes when x ≤ cap. Choose a fixed schedule of pass/fail tests before seeing the cap history. The auditor sees only the scheduled answers and knows which tests were scheduled. No other live verdicts are supplied.

| Question | Required tests on each date | Theorem in Lawmarker.Probe |
| --- | --- | --- |
| Did the cap ever exceed known b? | b + 1 if b < N | `wider_iff` |
| Same question, b revealed after scheduling | Every level 1 through N | `all_baselines_iff` |
| Did any known action x benefit? | That date’s x if b < x ≤ N | `used_iff` |
| Same question, actions revealed after scheduling | Every level above b through N | `all_actions_iff` |

Each row is necessary and sufficient under those assumptions. Extra tests are harmless. To see the necessity, omit one required test at x. Compare caps x − 1 and x at that date, with caps zero everywhere else. The two complete tables differ only at the missing test (`missing_pair`, `target_iff`). Testing 6 against a reference of 5 detects every widening, but caps 6 and 8 both allow 6 and disagree about 7.

### 3. Did the applicant’s edits make the difference?

Fix a single action and its pass/fail sequence under every version. Each edit writes a complete rule. Skip the applicant’s edits, keep every other edit exactly as written, and evaluate the same action on the same date. The surviving rule is the last one written by somebody else, or the original if none survives. The applicant’s edits made the difference if the live action passes and this replay rejects it.

Choose which individual writer labels to record **after seeing the verdict sequence but before seeing the writers**. Each label says Applicant or Other. Theorems `Author.labels_iff`, `Author.suffix_iff` and `Author.auditor_iff` give the exact rule for an auditor that must be right for every assignment of writers.

- If the final action fails or the verdict never changes, no labels are needed.
- Otherwise record every edit from the **first change of verdict in either direction** through the decision. Include edits that repeat a verdict.

**Why enough?** Read the recorded edits backward. Use the latest outside writer’s verdict. If there is none, every earlier version agrees with the reference.

**Why necessary?** For any omitted edit in that stretch, some earlier version has the opposite verdict. Let that earlier version be the last surviving one, with all later edits written by the applicant. Now make only the omitted edit an outside edit. The recorded labels agree and the replay flips.

This minimum concerns fixed selections of individual labels. It does not price compressed summaries or adaptive queries. The replay holds other edits fixed and assumes accurate records. It cannot establish intent, authority, influence over someone else’s writing, or which baseline is fair.

## Replay

Use Lean 4.24.0 with its bundled Std library. No Mathlib download is needed. Run from this directory.

```sh
lean Lawmarker.lean
```

To check the [source digests](../../checkpoints/lawmarker.sources.sha256) and reproduce the [verification log](Verification.txt), run these commands **from the repository root** with Lean 4.24.0, Python 3 and GNU coreutils available.

```sh
sha256sum -c checkpoints/lawmarker.sources.sha256
sh examples/lawmarker/check.sh
```

The script compiles with warnings treated as errors. [Audit.lean](Audit.lean) replays the declarations over a fresh Std environment using Lean’s kernel and checks theorem dependencies against the three standard axioms listed in the script. It rejects new axioms, unsafe declarations and partial declarations. See `Verification.txt` for the run record. The count includes Lean-generated lemmas.

[controls.py](controls.py) independently enumerates small examples, including 43,690 pairs of verdict histories and writer assignments through seven edits. These checks supplement the general proofs. The interactive page illustrates the results with a separate JavaScript implementation.
