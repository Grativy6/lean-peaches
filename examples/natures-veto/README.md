# Nature’s Veto

*Christopher D. Pang with Hearthline · A second council experiment · 24 December 2026*

[Bulletin board](../../WORKSHOP.md#natures-veto) · [Peachédex 160](../../peachedex/guide/160.md) · [First council · Who Gets the Veto?](../who-gets-the-veto/README.md) · [Proof map](#proof-map) · [Replay](#reproduce)

**When can we know what to do at the deadline while the cause of every silence remains unresolved?**

[Download the repository](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open [examples/natures-veto/index.html](index.html) in a browser. GitHub displays the HTML source. The experiment works offline.

## Three silent seats

The opening board has two yes votes and three blanks. At most two seats can lie or refuse and at most two accurate votes can be late.

If the model were unsafe, both yes votes would be lies. That would leave no room for a refusal. All three blanks would have to be late. Only two delays were allowed.

**The decision is forced.** One or two seats refused. Any of the three could have been late. Any of them could have refused. The six assignments give the same decision. In another run, replace one blank with a timely no and the decision becomes ambiguous. Try **One more no**.

## What the clock gives us

One officer has a reliable snapshot of n named seats at the cutoff. Each on-time reply is yes or no. There is a common binary truth. Every nonfaulty evaluator answers correctly. At most k seats can act arbitrarily, including lying or refusing. Up to s additional honest votes can be late. A missing seat charged to k is called a refusal for accounting purposes. This classification makes no claim about motive.

The deadline fixes the record. A bound on honest delays is a separate assumption. If every honest reply could still be in transit, the all-blank board fits both truths, even with perfect honesty. The proof does not cover tampering with the snapshot, errors in the common test itself, or enforcement of the decision.

## A second blank can settle the vote

Choose **Try five seats, two faults, one delay**. Suppose the board shows **yes, yes, no, no, blank**. Both yes votes could be lies. Both no votes could be lies. The blank could be the one honest delay either way.

Now try **two blanks**. This board reads **yes, yes, no, blank, blank**. Only one blank can be late, so at least one seat has spent a fault by refusing. The two yes votes cannot both be lies.

Compare the same two records with a different operation. Cover up the fourth answer on the first board with your thumb. The person still voted. You have learned nothing about a second absence at the deadline. The unsafe explanation still works.

[Lean proves the exact result for five seats](NaturesVeto.lean#L535). [The general proof](NaturesVeto.lean#L300) locates the hardest number of blanks for any council.

## Three different questions

Write y, z, w for the counts of yes, no and missing. At least f = max(0, w − s) blanks must count as faults.

| Question | Necessary and sufficient test |
| --- | --- |
| Could the truth be safe? | z + f ≤ k |
| Could the truth be unsafe? | y + f ≤ k |
| Does this record force release? | z + f ≤ k < y + f |
| Does this record force withholding? | y + f ≤ k < z + f |
| Is every feasible board with exactly w blanks decidable? | n − w + 2f > 2k |
| Is every feasible board of size n decidable? | n > 2k + s |

If both truths fit, no guaranteed verdict is available. If neither fits, the stated assumptions and the observation contradict each other. A class with w blanks exists precisely when w ≤ n and w ≤ k + s. The fixed-w guarantee is vacuous for empty classes.

The fixed-w test is also n + |w − s| > 2k + s for w ≤ n. The hardest count is w = min(n,s). For n = 5, k = 2, s = 1 the only feasible count that defeats a guarantee is one blank. Two blanks force at least one refusal and leave just one possible liar among three speakers.

When a rule exists on a collection of visible records, simple majority among timely votes works there. At the universal bound, k + 1 yes votes also suffice. The cautious rule releases only on forced-safe boards. On ambiguous boards it withholds by policy. The theorem about that policy guarantees no unsafe releases, and it permits false negatives there.

## Give everyone the benefit of the doubt

For each public board, choose a single hypothetical labeling with exactly f refusals. Assign the rest of the blanks to honest delays. Any truth that could explain the board still explains this same labeling. Run a full-information rule on the hypothetical history. If the rule was guaranteed for every allowed history in this visible class, the result is guaranteed without access to the true labels.

That argument works for **any collection selected by visible records**. Real labels can still improve a particular decision. With two faults and one allowed delay, a verified refusal after two yes votes and a no forces a safe verdict. The same votes with a late reply fit both truths.

On feasible labeled histories a single bit answers whether the refusal count plus the larger visible vote count exceeds k. When it does, only the strict majority can be right. Otherwise both truths fit. The full labels convey no more information about the verdict than the board and this bit.

## Proof map

The independent [Lean module](NaturesVeto.lean) uses only Std. The [verification record](Verification.txt) lists the source line and axiom dependencies of each named theorem.

| Section | Statements in namespace Deadline |
| --- | --- |
| Exact costs of a proposed truth | count_iff, fits_iff, forced_iff |
| Eliminating the referee | generous_iff, shared_history_iff, remove_referee, labels_cost_zero |
| Policy and information | cautious_maximal, possible_rule_iff, majority_iff |
| Bound for each class and all classes | slice_nonempty_iff, fixed_missing_iff, distance_iff, deadline_iff, enough_yes_iff, referee_iff |
| No bound on delays | all_late, no_delay_bound |
| Value of real labels | resolve_iff, one_bit_iff |
| Individual missing names and totals | unresolved_seat_iff, count_varies_iff, verdict_without_count_iff |
| Worked examples | three_silent_seats, exactly_one_or_two, one_more_no, fourth_chair, one_blank_is_hardest, six_explanations |

## Reproduce

Run these commands from the `examples/natures-veto` directory. Use the included Lean 4.37.0-rc1 toolchain pin and Python 3.10+. The checks use fresh build directories.

```sh
lean -DwarningAsError=true NaturesVeto.lean
python3 -B verify.py --dual
python3 -B check_cases.py
```

The dual run uses leanexport, leanchecker and lean4lean. Omit --dual to compile and inspect the theorem inventory and axioms without the second reader. [Examples.txt](Examples.txt) records the independent enumeration through seven seats. The Lean proofs apply to arbitrary natural-number sizes and budgets.

### Optional comparison with Who Gets the Veto?

The [two extra theorems](bridge/CouncilBridge.lean) prove exact agreement with the earlier definitions of possible records and correct rules. The previous study in this checkout includes the [original Council.lean](https://github.com/Grativy6/lean-peaches/blob/c54ae89b98a28ad5fc639dff73e4b137c87be193/examples/who-gets-the-veto/Council.lean) from Peachédex 159. The script checks its digest. The [bridge record](bridge/Bridge-check.txt) is separate from the 46 main theorems.

```sh
python3 -B verify.py --dual --council ../who-gets-the-veto/Council.lean
```
