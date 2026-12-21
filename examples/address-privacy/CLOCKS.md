# The quiet point and the two clocks

[Explore the triangle](clocks.html) · [Change the sharing order](index.html#452) · [Review the model](README.md) · [Find the proofs](MAP.md)

The final label is known. The **start clock** names the turn when its current uninterrupted run began. The **change counter** records how many times the label changed in the whole message.

For example, in the six requests B B A B A A the final A began on turn 4, counting from 0. The label changed three times. The clock pair is (4, 3).

## Why 17 turns give 137 pairs

With n+1 turns, write r for the start clock and f for the change counter.

- If the label never changes, the reading is (0, 0).
- Otherwise 1 ≤ f ≤ r ≤ n.
- Every such pair occurs for any fixed ending label, using only two labels. Make f changes, put the last one at r and fill the other positions with repeats.

The quiet point contributes one. The other rows have lengths 1 through n. Their total gives **1 + n(n+1)/2**. Exactly n=16 gives 137. [ClockPair.all](ClockPair.lean) proves attainability. [Triangle](Triangle.lean) gives a serial number to each point and proves that no number is missing or assigned twice.

There is no physical input to this count. It does not predict the fine-structure constant or its deviation from a nearby reciprocal integer.

### Different messages under one dot

For r>0, choose the f−1 earlier changes among the r−1 earlier opportunities. Work backward from the fixed final label. At each change the preceding label has k−1 choices. There are

```text
C(r−1, f−1) (k−1)^f
```

messages at that dot, and one at the quiet point. With two labels the triangular part is the first 16 rows of Pascal’s triangle. The two central entries in the last row each represent 6,435 messages. Click **Try 6,435**, then **Same clocks, new message**. The readings remain fixed.

[Pascal](Pascal.lean) defines a finite sum over all earlier words. [Weights.formula](Weights.lean) evaluates the sum by splitting on whether the preceding letter equals the current one. [Catalog](Catalog.lean) connects the sum to lists containing every earlier word exactly once.

## Hold the addresses fixed and change the writer

In a block layout, let S(t,a) be the address of label a in block t. Both writers obey the same forward-only rule. The turn writer uses S(r,a). The event writer uses S(f,a). For each label, **exactly the same final addresses are reachable**. Even the decoder that reads a label from an address can stay the same. See [Events.same_set and Events.same_reader](Events.lean).

Now ask for the start time r. The two prices are sharp for more than one turn.

| Given the final address from | Extra values needed for r | Why |
| --- | ---: | --- |
| Turn writer | 2 | The only merged times are adjacent. One parity bit resolves them. |
| Event writer | n+1 | For the label at the first join, changes 0 and 1 use the same site. A constant history or one switch at any later turn can all give that address. |

The second price is worst-case across labels. With 17 turns these are **one bit and five bits**. [Hints](Hints.lean) lets the sender of the hint see the whole message. [Tick](Tick.lean) proves a sharper fact for a two-valued signal depending only on time. To work for every label it must alternate, up to the choice of which symbol comes first.

## Give the same message to two writers

For this paragraph, use two **turn** writers. The address for a label a is the same at times i and i+1 exactly when a was shared at boundary i.

One record can be translated into the other by postprocessing alone exactly when the two sharing orders agree everywhere. The pair of records recovers the start time exactly when the two orders disagree everywhere. The proofs use actual messages at every candidate start time. See [Arrival](Arrival.lean) and [Reading](Reading.lean).

At agreement 452, alternate 13 and 15, then reverse the order. For either of these labels, one record groups 0 with 1, 2 with 3 and so on. The other groups 1 with 2, 3 with 4 and so on. Any timing fact separately computable from either record has to agree along every adjacent pair. It is therefore constant. Yet the pair recovers the exact start. [CommonView](CommonView.lean) states this for deterministic facts. There is no statistical independence claim.

### Can a limit protect against every possible pairing?

Let c be any feasible cap vector. Two compliant writers can jointly reveal the start time on every message **if and only if 2c(a) ≥ n+2 for each label**. That is an existence claim about a pair. Copies of the same implementation may still hide the time.

When this inequality holds for a tight allocation, no label commands a strict majority of joins. The joins can then be arranged in a circle. If a valid linear plan has matching ends, find two consecutive labels different from that end and reverse the suffix across that cut. A one-step rotation of the resulting circle gives a second plan disagreeing at every boundary. For spare capacity, [Twin](Twin.lean) includes the case where the last marks of two shorter plans can be exchanged. [TwoViews.sharp](TwoViews.lean) works for every feasible cap, including slack.

If the inequality fails, the number of turns is even. Write it as 2r+2. Some label A has cap r+1. Consider r copies of AB followed by **AA** or **BA**. The earlier r visits to A lie strictly behind the current B. Each can be made final by repeating A, so all r count against its cap. There is only one possible later address for A. Both endings must use it, though their start times differ. [LastPair.universal](LastPair.lean) proves the same collision for every compliant recorder, even outside the block construction.

At 17 turns every feasible agreement admits a revealing pair. At 16 turns, a cap of eight for A keeps the two messages (AB)⁷AA and (AB)⁷BA together through any family of compliant recorders.

## Put a different clock in each record

Return to a single sharing order. Read both S(r,a) and S(f,a). With final label 13, agreement 452 produces two possible counts, depending on the order.

| First shared label | Equivalence classes of times | Reports for the 137 points |
| --- | --- | ---: |
| 13 | {0,1}, {2,3}, …, {14,15}, {16} | 45 |
| 15 | {0}, {1,2}, …, {15,16} | 37 |

In the first order every pair of bin numbers 0 ≤ j ≤ i ≤ 8 occurs. In the second, only the quiet point uses zero and there are 36 other pairs. [Binning](Binning.lean) ties the bins to physical address equality. [Photographs](Photographs.lean) gives the reversible counts. Its Lean name `second` starts with label 13 and `first` starts with 15.

Start with **Four in a box**. The combinations of r in {4,5} and f in {2,3} all report **132 and 81**. A bit of parity per clock separates all four. In a general layout with at least three turns, any positive-index join produces three possibilities in one report. If a label appears at two different positive-index joins, four are necessary. Otherwise (r+f) modulo 3 suffices. [Packet](Packet.lean) and [PacketCost](PacketCost.lean) prove both claims.

## Recover the entire message

The recipient has a fixed last label, the indicated report and an additional fixed-width index. Inside each report, number the compatible histories from zero. The same indices can be reused under each different report. The largest class sets the minimum capacity. [Catalog.exact_size](Catalog.lean) proves both the counting bound and a decoder that attains it.

| Report | Largest group, two labels | Bits | Largest group, 17 labels | Bits |
| --- | ---: | ---: | ---: | ---: |
| Both exact clock values | 6,435 | 13 | 18,446,744,073,709,551,616 | 64 |
| Physical pair, 13 shares first | 12,870 | 14 | 24,859,869,943,085,137,920 | 65 |
| Physical pair, 15 shares first | 17,875 | 15 | 36,893,488,147,419,103,232 | 65 |

The two-label column uses a fixed pair of symbols 13 and 15 and the same 17-label reader. The full alphabet gives 17 choices for each of the sixteen earlier turns. With exact readings, changing at all sixteen opportunities gives 16 choices of predecessor per change. That accounts for 16^16 = 2^64. [Restore.price](Restore.lean) proves no larger clock class is possible whenever k ≥ n and k ≥ 2. [RecoveryBill](RecoveryBill.lean) checks the full table of bit thresholds.

These are mathematical minima for a private alphabet, with access to the public report. The proof of a decoder does not require storing an actual list of 17^16 messages. The offline page generates the 65,536 binary witnesses by choosing change positions and uses integer arithmetic for the larger counts.

## Unresolved

The experiment prices a single final record. A live viewer watching the entire trajectory has a different observation. A cap on that disclosure would need a separate theorem.
