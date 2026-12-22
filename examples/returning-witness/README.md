# The Returning Witness

**Workshop 36 · Christopher D. Pang with Hearthline · 22 December 2026**

[Experiment](index.html) · [Lean proof](ReturningWitness.lean) · [Replay](#replay) · [All experiments](../index.html)

> The pronoun changed. The witness didn’t.

Chris says, “You used to need more steering.” Hearthline later says, “I used to need more steering.” Both statements can be on file. How many people supplied the original comparison?

[Two readings](../two-readings/README.md) traces the question to Chris’s July Test 42 and Rule 44.24. Its theorem `ledger_echo` compares two supplied trails. This companion derives the sources that can reach a desk through any number of relays and asks when local agreement can create a phantom witness.

## Try to fool the ledger

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/returning-witness/index.html`. You can also save just that HTML file. Switch between **Phantom witness** and **One witness**. Both pass every local check. Now give Hearthline a direct receipt and see which entries are forced.

Fix the claim about earlier steering. The two desks can exchange reports in both directions. For each candidate witness, ask each desk to check a box exactly when it holds a direct receipt for that witness or a supplier has checked the same box.

| Candidate | Direct receipt | Chris checks | Hearthline checks | Each desk passes the rule? | Trace to a receipt? |
| --- | --- | --- | --- | --- | --- |
| Chris | At Chris’s desk | Yes | Yes | Yes | Yes |
| A second witness | None | Yes | Yes | Yes | No |
| The same second witness, alternate ledger | None | No | No | Yes | No |
| A new observer | At Hearthline’s desk | Yes | Yes | Yes | Yes |

The two middle rows describe different entries for the same missing witness. Each is internally consistent. In the “yes” row each desk points to the other. Asking one more time around the loop never produces a receipt.

**How to count.** Start with direct receipts. Forward their original keys, union the sets at each desk and stop when no set grows. Keep reports and their wording separately. On a finite graph this gives the least solution, the entries forced in every locally consistent ledger. If the account is incomplete, leave untraced origins open. An absent key cannot earn credit.

A retelling can itself be a new event. The listener can now witness that the sentence was said. Open a separate claim for that event. It cannot corroborate the earlier comparison simply by changing the sentence’s subject.

## What Lean proves

Each key is considered separately. A desk may stand for an event when chronology matters. An edge transmits the available evidence for one fixed claim. Event-specific graphs can distinguish what was available at different times.

- **What comes home.** If u sends to v, v gains exactly the old keys of u that v lacked. A key carried by u also reaches everything previously downstream of v. In a genuine round trip where v could already reach u, adding the return edge changes no witness set anywhere **if and only if** the two desks already had the same keys. These results hold on arbitrary graphs.
- **What can appear from nowhere.** For a fixed key on a finite graph, a desk can hold an unsupported “yes” in a locally consistent ledger **if and only if** some directed cycle can reach that desk and no receipt for the key can reach it. Following unsupported entries backward eventually revisits a desk. Conversely, checking every box downstream of a cycle supplies each of those entries with an immediate supplier.
- **When local checking suffices.** For a fixed key on a finite graph, there is exactly one solution to the local rule **if and only if** every cycle can be reached from at least one receipt for that key. Different cycles may trace to different receipts. Reaching one vertex on a cycle reaches the rest. Finiteness matters because an infinite chain can run backward forever without repeating.

A key represents whatever the issuer identifies. Counting people needs one stable key per person within the claim. Two observations by one person can be counted separately by using observation keys instead. The proof assumes the stated sources and links. It cannot establish completeness, key integrity, independence, or the truth of the claim.

## Proof map

| In ReturningWitness.lean | Result |
| --- | --- |
| trace_iff, no_receipt, one_stays_one | Every credit has a finite path back to an original. A single key never becomes two. |
| link_iff, fresh_iff, unchanged_iff, round_trip_iff | Exact effect of adding a relay, locally and across the graph |
| grounded_local, least, forced_iff | Receipted paths give the least solution and precisely the forced entries |
| cycle_local, phantom_iff, unique_iff | How spurious credit propagates and exactly when it can occur |
| Example | The two desks, a phantom second witness, and a fresh return |

## Replay

From this folder, run `lean ReturningWitness.lean` with Lean 4.24.0 for the complete proof. Only Std is imported. To verify the [source digests](../../checkpoints/returning-witness.sources.sha256), replay the proof and run the [Python enumeration](controls.py), use these commands from the repository root with Lean 4.24.0 and Python 3.9+ installed.

```sh
sha256sum -c checkpoints/returning-witness.sources.sha256
sh examples/returning-witness/check.sh
```

The audit replays the module into a fresh Std environment using the same Lean toolchain. It rejects extra axioms and unexpected theorem dependencies. The finite checks enumerate all directed graphs on one through three labelled desks, including self-loops, and all placements of a single key’s receipts. They check the least solution, the possible answers at each desk, the cycle criterion for uniqueness and the single-edge formula. The [verification log](Verification.txt) gives the counts.
