# Chain or Cut

**Workshop 43 · Christopher D. Pang with Hearthline · 22 December 2026**

[Try the experiment](index.html) · [All experiments](../index.html) · [Replay](#replay) · [Read the Lean proof](ChainOrCut.lean) · [Check the replay](Verification.txt)

> Two teams publish the same result. What kind of receipt would let an auditor distinguish independent discovery from actual use of a particular earlier source?

**A receipt works exactly when it separates every pair of histories that look the same to the public but disagree about use.** This specifies the information required. Many formats can carry it.

## Start with the missing link

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/chain-or-cut/index.html`. The starting record is `101?`. Read each route from the source to the result, review first and pretraining second.

| Record | Through review | Through pretraining | What follows |
|---|---|---|---|
| `1010` | Source supplied an idea. It stopped there. | The model learned it. The result did not use it. | Independent of this source |
| `1011` | Same | The model learned it. The result used it. | Dependent on this source |
| `101?` | Same | The model learned it. Final use is unknown. | Both histories fit |

Select the question mark twice. Everything else, including the public result, stays fixed. Even the unusually strong evidence that the model learned this contribution leaves the decisive question open. Mere presence in a dataset establishes less.

What if we track everything? If the record captures every actual transfer in this model, both routes are fully known. A log of every document read can still leave the last link unresolved. The test for any proposed log is whether two histories with opposite answers could produce it.

The source here is a specific earlier artifact that could have existed on both routes. If the question concerns a new private submission, its creation date can rule out an earlier pretraining run as a route from that submission. An older public version would be a different source. Fix which one matters before beginning the audit.

“Dependent” means that the selected contribution traveled from the named source to the result. Influence can coexist with independent work. The model does not determine intent, credit, misconduct, or legal rights. It makes no finding about a real training corpus, research group, or organization.

## The proof in three steps

### 1. Separate the histories

In `exact_iff`, a history has a public view and a fact of interest. A relation says which reports an issuer can produce in that history. This allows several reports per history. A missing report can be represented by a special symbol if silence is observable.

* **Necessity.** If opposite histories share both the public view and an admissible receipt, a reader would have to return two answers to one input.
* **Sufficiency.** Answer yes when some matching history has the property. Separation ensures every compatible history agrees. This is an existence proof in classical logic. It need not give an efficient way to search an arbitrary family.

The theorem scores only reports that can occur. If no history fits a purported receipt, reject it separately. In the four-link experiment every receipt has at least one completion.

A trusted witness who already knows the answer can report it with one bit (`trusted_bit`). If the public view already settles it, no extra bit is needed. A stamp anyone can issue in either history fails (`common_report`). Processing an insufficient log again, however elaborately, preserves the collision (`same_log`, `Diamond.training_blind_spot`).

### 2. Trace a chain or certify a cut

For a factual interpretation, model actual transmission of the particular contribution by directed edges. A path is a finite series of those transmissions. A cut places the source on one side and the result on the other, with all edges leading out of the source side blocked.

A partial receipt supplies a lower graph of confirmed links and an upper graph of possible links. Every admitted history must lie between them. When each extreme is itself an admitted history, Lean proves the following exact test on graphs of any size.

| What the auditor can exhibit | What is certain |
|---|---|
| A path in the lower graph | The contribution arrived in every history. |
| A cut in the upper graph | The contribution arrived in no history. |
| Neither | The lower and upper graphs give opposite histories. |

Why a cut? When the result cannot be reached, take the entire set of vertices reachable from the source. It contains the source, excludes the result, and has no outgoing edge. This constructs the required partition (`cut_iff`).

The paths and cuts stay sound even if the extremes cannot occur. Necessity needs more care. Consider two pairs of possibilities.

* `1100` or `0011`. Every world carries the source. There is no single path they share.
* `1010` or `0101`. Neither world carries it. Combining links from different worlds invents paths.

Both reduce to `????` if each link is recorded separately. In the experiment, select **Forget which links go together**. The receipt loses exactly the information that settled the question. See `Diamond.correlations`. The general separation theorem still works on the actual joint histories.

For a practical audit, ask which unique contribution was at issue, which versions existed when, which people or systems could have transferred it, and who can verify that an excluded route really is excluded. A dated prior draft can rule out a later submission as the origin of material already in that draft. An access log records opportunity. An empty log can rule out a route only with support for its coverage and integrity. Leave unverified links open.

### 3. Measure the cost

In the experiment there are two disjoint routes. Each intermediate can independently produce the same idea. The first link says whether the named source supplied the idea at that intermediate. The second says whether the final result drew on that intermediate's version. Thus the bits `a b c d` give the Boolean formula **(a AND b) OR (c AND d)**. The theorem `Diamond.reach_iff` connects the formula to the graph. All assignments to blank links are allowed.

The link positions in a receipt are labeled. A reading means one verified link value. Message length, evidence size, and search effort are different costs.

| Task | Exact cost in this model |
|---|---|
| Communicate the verdict from a trusted witness when both answers remain possible | 1 bit |
| Exhibit a shortest conclusive set of labeled link readings for any particular full history | 2 readings |
| Decide from scratch by choosing the next unread link after each response | 4 readings in the worst case |
| Choose a fixed set of links that always suffices | All 4 links |

The six irreducible receipts are `11??`, `??11` for dependence and `0?0?`, `0??0`, `?00?`, `?0?0` for independence. A blank carries no hidden signal about which readings a witness chose to present. A valid certificate must hold under every completion. A protocol allowing the witness to encode extra information through that choice is a different problem.

Select **Try an audit**. An adversary answers 1 on the first query on each route and 0 on its second. Until both routes have been checked twice, an unbroken route could still carry the source. All answers remain compatible with a single complete history at the end of each play.

For an arbitrary partial receipt that is still open, count the blanks on routes with no known zero. This count is the exact worst-case cost. Lean verifies two local inequalities on every record. Every legal first question has some reply that reduces the cost by at most one, and some first question guarantees a drop of at least one. Induction proves `Diamond.adaptive_iff` for all budgets. The stopping rule requires agreement of all compatible histories.

| Remaining readings in the worst case | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Partial records | 42 | 20 | 14 | 4 | 1 |

Of 81 partial records, 17 confirm use, 25 certify independence and 39 remain open. Of 16 full histories, 7 carry the source and 9 do not. These counts give no empirical odds.

For **any number of two-link routes**, `Routes.forces_use_iff` requires both links on one route, and `Routes.forces_nonuse_iff` requires a blocked link on every route. `Routes.fixed_monitor_iff` shows that a fixed plan which always decides needs every link. Any omitted link could be the only difference between two opposite histories. The adaptive cost theorem is specific to the four-link experiment.

## Replay

With Lean 4.24.0 and Python 3.8 or newer installed, run the commands from the repository root.

~~~sh
sha256sum -c checkpoints/chain-or-cut.sources.sha256
sh examples/chain-or-cut/check.sh
python3 examples/chain-or-cut/controls.py --details
~~~

The standalone proof requires only Std. Inside `examples/chain-or-cut`, run `lean -j2 -s65536 -DwarningAsError=true ChainOrCut.lean`. The [complete check](check.sh) also loads compiled declarations, replays them in a fresh Lean environment with Init and Std, and inspects the axioms of all theorems including generated lemmas. It rejects user axioms and unsafe or partial declarations. The allowed standard dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The source contains 39 explicit theorem statements. The larger replay count includes lemmas generated by Lean. The replay uses the same Lean kernel. The [Python control](controls.py) independently enumerates full histories, follows graph paths, tests all possible cuts, and computes the minimax cost by searching every possible next query. The browser is a separate implementation of the finite model. Its display and the assumptions about what an actual audit can observe are outside the formal proof.
