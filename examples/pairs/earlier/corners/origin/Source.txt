# The Pitch and the Weld

**Peachédex 152 · Gen 2, entry 01**

[Bulletin board](../../WORKSHOP.md#the-pitch-and-the-weld) · [Directory](../DIRECTORY.md) · [Proofs](#workshop-map) · [Replay](#replay) · [Digests](../../checkpoints/the-pitch-and-the-weld.sources.sha256)

Question by Chris Pang. Formalization and experiment by Hearthline (ChatGPT). December 23, 2026.

> What's necessary AND sufficient to distinguish competence from the ability to convince someone you're competent?

[Download the repository](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open [the offline workbench](index.html) in `examples/the-pitch-and-the-weld`. On GitHub the HTML link shows the source.

Log a **Repair** pass or failure. Try each hypothetical vote **without the pitch**. Then restore the sample and try the opposite order. The original room gave us only the vote with the pitch.

## Seven passes. One failure. A yes from the room.

The first three jobs each have two passes. Repair has one pass and one failure. Suppose the entire record can contain at most one false failure and one false pass.

| Possible worker | Why the log fits |
| --- | --- |
| Meets every standard | The repair failure was false. |
| Falls short on repair | The repair pass was false. |

The listener said yes with the pitch. Perhaps the pitch won the vote. Perhaps the listener would have said yes anyway. Cross those two possibilities with the two workers. **Every one of the four combinations fits the very same evidence.** Open *Inspect the surviving histories* to see the witnesses.

One fresh repair trial resolves the work either way. A pass would make two false passes necessary to hide a weakness there. A failure would give two false failures if every standard were met. Any other job still allows a pass that settles nothing. And even perfect work evidence leaves the silent vote open.

## What earns the distinction?

In any model, a reader can recover a target on all attainable records **if and only if every pair of histories that disagree on the target has disjoint possible records**. Necessity follows by giving the reader a shared record. For sufficiency choose any compatible history and read its target. Agreement makes that choice harmless. This is a logical existence theorem. The browser actually enumerates the small finite model below.

Our model gives the two questions different evidence.

- **Work.** Fix the tasks, conditions and pass standard first. Each job has a stable binary truth. Competence in this scope requires every one. Scoring may make at most *a* false failures and *b* false passes across all trials combined. Errors may concentrate anywhere. Unlimited rehearsal or a biased evaluator might invalidate the limits. Replaying a recording supplies no new trial.
- **Pitch.** A win means one specified listener would reject without this pitch and accept with it, keeping the underlying evidence and decision context fixed. A general persuasive talent would require a wider definition. No conclusion about deception follows. The silent vote is a potential outcome. A previous poll, another listener or a recording of the actual speech cannot supply that missing fact by itself.
- **Pairing.** Every compatible worker can be paired with every compatible audience. This models a refusal to infer a link without evidence. Other restrictions may change the answer. These welding labels illustrate a logic problem, with no claim about real certification or real people.

For a coherent record let F be total failures and yᵢ the passes on job i.

| Work result | Exact condition |
| --- | --- |
| Yes | Every yᵢ > b |
| No | F > a |
| Still open | F ≤ a and some yᵢ ≤ b |

First check that at least one table fits. An incoherent log earns no verdict. For the open case, compare the all-good table with the table whose only weak job is the one short on passes.

The pitch effect is settled exactly when the silent vote is yes, the pitched vote is no, or both votes are known to be no without and yes with. The joint answer requires both checks. In particular, the initial sample needs exactly two further observations in the model that grants a perfect silent control for one observation.

## What is steering worth?

For n ≥ 1 jobs, these are exact worst-case trial counts for deterministic decisions guaranteed correct within the stated error limits.

| Plan | Trials from scratch | Four jobs, a = b = 1 |
| --- | --- | --- |
| Fixed in advance | n(a + b + 1) | 12 |
| Choose after each result | n(b + 1) + a | 9 |

The saving is **(n − 1)a**. With only false passes, adapting saves nothing in the worst case. A fixed panel has to prepare every job for all the errors. An adaptive examiner spends the shared failure allowance only once.

On any open log the exact remaining worst case is

**a − F + Σᵢ max(0, b + 1 − yᵢ).**

Choose any job with yᵢ ≤ b. A pass removes one missing pass. A failure uses one unit of slack or ends the audit. To force the lower bound, answer with failures until all slack is spent, then pass every trial. That path always has an all-good explanation. Until the final shortage is filled, a rival survives. Retesting a covered job can waste a move. Delaying access to a perfect silent control never makes it cheaper.

## Whose hands went up?

The second tab keeps the audience of four fixed and changes the pairing. If C of N people would say yes without and P with the pitch, then the exact possible number won over ranges from **max(0, P − C)** through **min(P, N − C)**. Every integer in between is attainable. The totals force a unique number exactly when at least one vote is unanimous. If you separately know nobody turns away, the net change suffices.

## Workshop map

| Module | Start here |
| --- | --- |
| [Bench](Bench.lean) | `two_worlds` builds a rival from a shortfall. |
| [Fixed](Fixed.lean) | `separates_iff`, `budget_iff`, `unique_optimum` give the exact fixed plan. |
| [Live](Live.lean) | `cost_iff`, `optimal_first`, `start_iff` and `zero_jobs` cover decision trees. |
| [Hearing](Hearing.lean) | `separation_iff`, `heard_only` and `vote_iff` expose the missing control. |
| [Hall](Hall.lean) | `people_iff`, `unique_count`, `no_backlash` track the paired votes. |
| [Verdict](Verdict.lean) | `both_iff` combines the rooms. `unbounded_rehearsal` removes the pass limit. |
| [Encore](Encore.lean) | `all_four_iff`, `nine_only_if_right`, `ninth_pass`, `ninth_miss` and `applause_still_open` give the worked example. |
| [Joint](Joint.lean) | `add_one`, `exact_joint`, `last_two` price an ideal control. |

**Evolution notes.** Read [Free to Open](../free-to-open/README.md) for the two surviving histories, [Who Goes First?](../who-goes-first/README.md) for the missing counterfactual, and [Before One](../before-one/README.md) for fixed versus adaptive questions. These are reading links. The proof uses only Lean's standard library. The directory number is separate from the numbered workshop sequence.

## Replay

From the repository root check the files, then enter the study directory. The [standalone proof](PitchAndWeld.lean) and the eight modules declare the same 57 public theorems. The verifier compares both editions. Use Lean 4.37.0-rc1 and Python 3.10 or later.

```sh
sha256sum -c checkpoints/the-pitch-and-the-weld.sources.sha256
cd examples/the-pitch-and-the-weld
lean -DwarningAsError=true PitchAndWeld.lean
python3 -B verify.py
python3 -B verify.py --dual
```

The last command requires the release's `leanexport`, `leanchecker` and `lean4lean` on PATH. It checks all 57 public theorems from one shared export. See [Verification.txt](Verification.txt) for the proof dependencies and run record. The Python checks independently solve 28 small games and enumerate paired votes through eight people.

The optional [browser test](test_ui.py) (`python3 -B test_ui.py`) uses Python Playwright and its Chromium browser. Set CHROMIUM to an alternate Chromium binary if needed. Browser checks and the interactive illustration are separate from the proofs. Use **Open receipt** for the six [sample records](receipts). Compare [the opening log](receipts/start.json) with [a ninth pass on the wrong job](receipts/wasted-pass.json). A replay checks internal consistency, with no authentication of who made a record.
