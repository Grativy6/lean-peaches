# The Christmas Councils

*Christopher D. Pang with Hearthline · Lean PEACHES · Christmas Eve 2026*

[Read the bulletin board](../../WORKSHOP.md#the-christmas-councils) · [Choose a council offline](index.html) · [Proof map and replay](#proof-map-and-replay)

A release officer has to decide what the board proves. Each council changes one thing the officer can count on. Try to keep two explanations alive, one in which the model is safe and one in which it is unsafe.

| Council | What changes? | Read | Play offline |
| --- | --- | --- | --- |
| I · Who Gets the Veto? | A refusal is confirmed. | [#159](../../peachedex/guide/159.md) · [First proof map](../who-gets-the-veto/README.md#proof-map) | [The fourth chair](../who-gets-the-veto/index.html) |
| II · Nature’s Veto | A clock replaces the referee. | [#160](../../peachedex/guide/160.md) · [Second proof map](../natures-veto/README.md#proof-map) | [The deadline](../natures-veto/index.html) |
| III · Under the Thumb | A vote can arrive and then disappear. | [#161](../../peachedex/guide/161.md) · [The thumb](#the-thumb) | [Cover a vote](UnderTheThumb.html) |
| IV · The Open Draw | A public rule selects a secret group. | [#162](../../peachedex/guide/162.md) · [The open draw](#the-open-draw) | [Add a fifth name](OpenDraw.html) |

[Download the repository](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open [examples/christmas-councils/index.html](index.html) in a browser. GitHub displays the HTML source. All four experiments work offline.

## Under the Thumb and The Open Draw

Can an officer make the right release decision when someone can cover a cast vote and leave what looks like an ordinary blank? How much does the officer need to know about who was selected?

## Two experiments

1. Open [Under the Thumb](UnderTheThumb.html). Select **Allow one cover**. Look at the hidden histories, then choose **Show public copies**. Scroll down and switch from five seats to six without changing a single visible reply.
2. Open [The Open Draw](OpenDraw.html). A says no and C says yes. Switch from four names to five. Nobody new speaks. Now choose **Just C**. Which two people could be leading the council? Does it matter?

Both pages work offline and carry their own Lean source and the joint verification record.

## The thumb

Each of n named seats can give one answer. There is a common binary truth. Every nonfaulty voter answers correctly. Up to k seats may lie or refuse, up to s additional honest votes can miss the deadline, and a separate actor can cover up to m votes that actually arrived. Covers cannot add, alter, duplicate or reassign votes. The officer sees just yes, no or blank for each seat. All budgets are upper bounds.

Write y and z for the visible yes and no counts, w for blanks, and f = max(0, w − s − m). At least f blanks must be charged as faults. To achieve this minimum, use as many delays as possible, then explain as many remaining blanks as possible with covered accurate votes. A hidden lie could occur, but it would never save a fault.

| Question | Exact test |
| --- | --- |
| Is safe possible? | z + f ≤ k |
| Is unsafe possible? | y + f ≤ k |
| Is safe forced? | z + f ≤ k < y + f |
| Is unsafe forced? | y + f ≤ k < z + f |
| Does a feasible board with w blanks exist? | w ≤ n and w ≤ k + s + m |
| Can a rule decide every board in that nonempty class? | n − w + 2f > 2k |
| Can a rule decide every feasible board of n seats? | n > 2k + s + m |

If both truths fit, the observation is ambiguous. If neither fits, the record contradicts the assumptions. The officer may adopt a policy for these cases, but a guess cannot establish a missing fact.

For the universal guarantee, release at k + 1 visible yes votes. Unsafe can never produce that many. Safe produces at least n − k − s − m. For necessity, leave min(n,s+m) blanks and split the rest as evenly as possible. At or below the bound each side has at most k votes. In either world everyone opposing the truth can be lying. Delays and covers explain the blanks. This works even when the officer sees all the names.

## The headcount

With k = 2, s = 1, m = 1, the visible replies yes, yes, no admit both truths at five seats. At six seats a third blank means someone refused. The two yes voters can no longer both be lying. Six seats still cannot settle every board. Two yes, two no and two blanks fits both truths. Seven seats suffice for every board.

Suppose a public selection rule allows a family of sizes, the same budgets apply to each size, and any k participants could be faulty. The reader gets only y and z. Use the **smallest allowed size large enough to hold all visible replies**. Every larger size adds blanks and can only cost more faults. Any truth possible at a larger size already fits at this smallest size. If no allowed size can seat everyone who spoke, the observation is impossible.

One rule works across the entire family exactly when every allowed size exceeds 2k + s + m. Neither the actual roster nor its exact size is an input to the threshold rule.

## The open draw

Suppose the public evidence also restricts who could have been unreliable. Each admissible plan names the reliable selected participants H, the unrestricted selected participants F, and the outsiders. The family of possibilities includes every allowed draw and every allowed allocation of faults. A rule can use the names on the visible replies. Outsiders leave blanks. Set t = s + m.

Compare any two plans P and Q, including a plan with itself. Can P explain a safe model and Q an unsafe one on the very same board? Exactly when **both** of the following hold.

- At most t reliable names in P lie outside the unrestricted seats in Q.
- At most t reliable names in Q lie outside the unrestricted seats in P.

A reliable yes from P could appear in the unsafe world only under a name Q permits to vote arbitrarily. Every other reliable name from P has to be hidden. The same reasoning applies in reverse. If both inequalities hold, show yes on H(P) ∩ F(Q), no on H(Q) ∩ F(P), and blanks everywhere else. That is a single shared board.

A guaranteed rule exists exactly when **every pair fails at least one of these tests**. Publishing evidence about the draw can remove pairs from consideration. The proof for arbitrary families is an existence criterion. The following family has a constructive decoder.

## A fifth name without a fourth vote

Arrange A, B, C, D clockwise. Select a secret leader and the next two names. Only the leader may lie or refuse. Both followers vote accurately. A thumb can cover one answer. The identities of speakers are visible.

| Visible replies | Possible draw | What happened |
| --- | --- | --- |
| A no, C yes | A → B → C | A lies, B is covered, C is accurate. Safe. |
| A no, C yes | C → D → A | C lies, D is covered, A is accurate. Unsafe. |

Add E between D and A. A draw starting at C now ends at E. A could not have spoken in that draw. The only compatible leader is A and C must be right. In a different vote, let the leader refuse and cover one follower’s reply, leaving only C visible. Either A or B could have led. Both put C in a reliable seat.

For the general rule, select r consecutive people from a public ring of N names, with N ≥ r. The first k ≥ 1 may act arbitrarily. The next t + 1 are reliable. Up to t reliable replies may disappear. Thus r = k + t + 1.

**The sharp condition for this selection procedure is N ≥ 2r − 1.** Look for a visible speaker every other visible speaker can reach in at most r − 1 clockwise steps. At least one reliable person spoke. In a sufficiently large ring the last speaker along the selected arc must therefore be reliable, and nobody earlier can pass the public test. Lean proves the chosen name is reliable in every compatible explanation.

This conclusion relies on a real restriction on the vulnerable roles. Merely seating an ordinary council in a circle grants no additional reliability. A public procedure can make a selection checkable. Its fairness, the eligibility of the original pool, whether the procedure was followed and the accuracy of a safety test are separate questions.

## Proof map and replay

| Source | Statements |
| --- | --- |
| [UnderTheThumb.lean](UnderTheThumb.lean) | Thumb.exact_covers_iff, fits_iff, delay_equivalence, forced_iff, fixed_blanks_iff, thumb_iff, smallest_iff, unknown_size_iff |
| [OpenDraw.lean](OpenDraw.lean) | OpenDraw.pair_iff, selection_iff, circle_iff, five_names_iff, start_revealed, silent_fifth_name, choose_reliable, read_circle_iff |
| [DeadlineBridge.lean](bridge/DeadlineBridge.lean) | Thumb.original_iff, deadline_bridge, identical_rules |

Run these commands from `examples/christmas-councils`. Use Lean 4.37.0-rc1 with Std and Python 3.10 or later. The two main files can each compile independently.

```sh
lean -DwarningAsError=true UnderTheThumb.lean
lean -DwarningAsError=true OpenDraw.lean
python3 -B verify.py --dual
python3 -B check_cases.py
python3 -B check_draw.py
```

[Verification.txt](Verification.txt) includes the theorem inventory, line numbers, axiom dependencies and joint export digest. The dual run uses leanexport, leanchecker and lean4lean. Omit --dual for the Lean compile and dependency audit alone. The finite checks in [Examples.txt](Examples.txt) and [Draws.txt](Draws.txt) test the formulas and the public decoder independently.

The three [optional comparison results](bridge/Bridge-check.txt) establish exact agreement with [Nature’s Veto](https://github.com/Grativy6/lean-peaches/blob/8e6324c59965180abb605f1208e18f41378ea1ef/examples/natures-veto/NaturesVeto.lean) after increasing its delay allowance to s + m. The neighboring directory contains the earlier file. The verifier checks its digest before building the comparison.

```sh
python3 -B verify.py --dual --deadline ../natures-veto/NaturesVeto.lean
```
