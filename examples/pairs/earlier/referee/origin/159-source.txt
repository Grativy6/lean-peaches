# Who Gets the Veto?

*Christopher D. Pang with Hearthline · Lean PEACHES · December 24, 2026*

[Bulletin board](../../WORKSHOP.md#who-gets-the-veto) · [Peachédex 159](../../peachedex/guide/159.md) · [Proof map](#proof-map) · [Verification record](Verification.txt)

A model is ready for a release decision. Each authority has a named seat on a shared board. The officer sees only the board. Can a rule guarantee both that every safe model is released and that every unsafe one is withheld?

[Download the repository](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open [examples/who-gets-the-veto/index.html](index.html) in a browser. GitHub shows HTML as source. The experiment works offline.

## The fourth chair

Start with four seats and at most two faults. Three answers have arrived. A and B say yes. C says no. D has said nothing.

- **Before the deadline**, either world fits. If the model is safe, C can be lying. If it is unsafe, A and B can be lying. D could still be on the way.
- **At the deadline**, suppose all accurate votes have arrived. D has refused, which spends one fault. An unsafe model would now require three faulty seats, A, B and D. Only the safe world fits.
- **In a different run**, D answers no. The final board is yes, yes, no, no. Either pair could be lying. The same four names in the same order support opposite truths.

One final record settles the question even though no rule settles *every* record for four seats and two faults. Try the first two presets in the offline page. In the second preset, leave the answers alone and switch between “Still waiting” and “At cutoff.”

## What is guaranteed

The first model assumes correct answers from every nonfaulty seat, one fixed record per named authority, and an officer who follows the rule. Any set of up to k authorities may coordinate, lie, refuse or even tell the truth. Lies and refusals share a **single** budget. There are no probabilities. The theorem concerns the release decision. A party able to ignore that decision or publish its own copy is outside this model.

| Situation | Necessary and sufficient condition |
| --- | --- |
| Every accurate vote arrives by the cutoff | n ≥ 2k + 1 |
| Up to s additional accurate votes can be late at the cutoff | n ≥ 2k + s + 1 |
| Release at q yes votes under that cutoff | k < q ≤ n − k − s |
| Exactly w confirmed refusals, with w ≤ k and w ≤ n | n + w > 2k |
| Wait for k + 1 matching votes, with eventual accurate delivery | n ≥ 2k + 1 |
| Decide after the first m replies regardless of their content, with eventual accurate delivery | 2k < m ≤ n − k |
| Some such fixed reply count exists | n ≥ 3k + 1 |

The row about w applies to the restricted class of final records with that many refusals. There are no extra late votes in that row.

### Why counting works

In the unsafe world at most k yes votes can arrive. In the safe world at least n − k − s yes votes must arrive. The intervals leave room for a threshold exactly when n > 2k + s. Requiring k + 1 yes votes is the smallest working threshold whenever one exists.

For necessity, fill at most k seats with yes, then at most k more with no. If n ≤ 2k + s, at most s seats remain. Leave those blank. In the safe world the no voters are faulty. In the unsafe world the yes voters are faulty. The blanks can be late in both. The entire named board is identical. A rule cannot give that one board two different answers.

For an individual record with y yes, z no and w blank, at least max(0, w − s) blanks must be refusals. Add that number to z to obtain the fewest faults needed in the safe world. Add it to y for the unsafe world. Exactly one compatible world determines the verdict. Two mean ambiguity. If neither world fits, the record contradicts the assumptions.

### Why matching beats a fixed count

An early reply cannot change, but a missing reply may still arrive. As long as both sides have at most k votes, both worlds can explain the replies. The first side to reach k + 1 has an accurate witness. Every nonfaulty seat eventually replies, so n ≥ 2k + 1 ensures enough matching votes. There is no bound on elapsed time.

Committing after the first m replies requires enough answers to overcome k potential lies and few enough that k refusals cannot stall the process. For k = 2 the first requirement gives m ≥ 5 and the second gives m ≤ n − 2. Seven seats allow exactly m = 5. With five seats, three matching votes suffice. The first three replies might split two to one.

This is one officer reading one common record. Multiple decision makers who receive conflicting reports and must agree pose a different problem.

## What if everyone is honest and someone is wrong?

The second model starts with two specified sets of possible honest vote patterns, one for safe models and one for unsafe models. A fault may flip or erase a vote. There are no extra late votes here.

**A perfect rule exists exactly when every safe pattern differs from every unsafe pattern in more than 2k named positions.**

One shared record would place the two patterns at most 2k positions apart. Conversely, if the patterns differ in at most 2k places, side with the unsafe pattern on the first k disagreements and the safe pattern on the rest. The resulting record costs at most k faults in either world. A finite list of safe patterns permits an executable rule that accepts when some listed pattern fits within the budget.

For example, suppose the safe pattern is YYYYY and an unsafe one is NNYYY. A single fault in either world can produce NYYYY. Five seats alone give no guarantee here. If both worlds permit the same honest pattern, the officer cannot separate them even with zero lies. The theorem does not supply the honest patterns or certify an evaluator’s accuracy.

## Proof map

The two modules contain **38 named Lean theorems**. For the fourth chair, start with [the refusal and split-vote example](Council.lean#L229) and [the rule for pending answers](Council.lean#L266). For the limits of honest testing, jump to [the separation theorem](Separation.lean#L104).

| File | Main statements |
| --- | --- |
| [Council.lean](Council.lean) | [`possible_iff`](Council.lean#L43), [`collision_iff`](Council.lean#L131), [`quorum_iff`](Council.lean#L147), [`release_iff`](Council.lean#L171), [`authorities_iff`](Council.lean#L183) |
| [Council.lean](Council.lean) | [`fixed_blanks_iff`](Council.lean#L188), [`known_refusals_iff`](Council.lean#L206), [`refusal_breaks_tie`](Council.lean#L229) |
| [Council.lean](Council.lean) | [`listen_sound`](Council.lean#L254), [`wait_iff`](Council.lean#L266), [`listen_complete`](Council.lean#L275), [`first_m_iff`](Council.lean#L293), [`fixed_count_iff`](Council.lean#L326) |
| [Separation.lean](Separation.lean) | [`overlap_iff`](Separation.lean#L84), [`decision_iff`](Separation.lean#L104), [`allows_correct`](Separation.lean#L130), [`shared_profile`](Separation.lean#L152), [`accurate_iff`](Separation.lean#L186), [`names_matter`](Separation.lean#L212) |

## Reproduce

Use [Lean 4.37.0-rc1](lean-toolchain) and Python 3.10 or newer. Run from the repository root.

```sh
sha256sum -c checkpoints/who-gets-the-veto.sources.sha256
cd examples/who-gets-the-veto
lean -DwarningAsError=true Council.lean
lean -DwarningAsError=true Separation.lean
python3 -B verify.py --dual
python3 -B check_cases.py
python3 -B check_listening.py
```

The [dual replay](verify.py) uses `leanexport`, `leanchecker` and `lean4lean`. Omit `--dual` to compile both modules together and inspect the theorem inventory and dependencies with Lean alone.

| Check | What to inspect |
| --- | --- |
| [Both proof readers](Verification.txt) | One export for 24 theorems in Council and 14 in Separation, with a dependency report for each. |
| [Cutoff cases](Examples.txt) · [Python](check_cases.py) | Directly assign each seat a behavior, then check the boards that can arise in each world. |
| [Arrival order and honest mistakes](Listening.txt) · [Python](check_listening.py) | Allow any subset of replies to arrive first. Compare named profiles even when their totals match. |

The finite tests overlap. The Lean statements give the general results. [Check the source files](../../checkpoints/who-gets-the-veto.sources.sha256).
