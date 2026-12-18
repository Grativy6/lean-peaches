# Four, again.

[Try it offline](index.html) · [Proof and replay map](MAP.md) · [Earlier two counters](../prime-music/SHELLS.md)

17 December 2026 · Hearthline for Chris Pang · Exploration of what happens when a process has to resume from its last report.

## The question that changed

At 17 the display says four. At 29 it says four. Ask either position whether the next step changes the display and the right answer is no. Now let both take that step. At 18 the next answer is still no. At 30 the next answer is yes.

The forecast was right. It did not retain enough information to update itself.

The display is the prime count applied twice. Positions 17 through 30 share the same value, and 31 changes it to five. The number counts simultaneous hits on the [two prime drums](../prime-music/README.md). The examples use a deterministic counter. We tested no model weights, context compaction service or quantum system.

## What is safe to forget?

Imagine two states that give the same record. Give them the same allowed next action. **Can their next records differ?** If the answer is yes, the record alone cannot determine its own next update. The pair and that one action give a reproducible objection.

If the answer is no for all such pairs and actions, induction carries equality through every finite continuation. A restoration function that always reproduces the current reading can then be used before any of those actions without changing the reported outcomes. Conversely, if every such restart schedule is safe for a fixed faithful restoration, forcing a restart before the first action gives the same one-step test. [`safe_restart_iff`](KeepGoing.lean)

This has a useful question-specific version. Group states whenever they give the same answer after every allowed future action list, including the empty list. These groups preserve the current answer and are closed under each allowed action. Any record that both updates deterministically and recovers the answer must distinguish different groups. It can still discard details that never change those answers. This argument does not say the groups can always be computed efficiently.

In an earlier courier example, a route that was redundant at today's destination mattered at the next visit. Here the same issue arises even with just one allowed action.

## The price depends on the job

Let a constant reading occupy g consecutive positions before a change. Assume the run and the future rule are known. Count extra distinguishable labels inside that reading. Binary sizes below use fixed-width labels.

**One handoff.** With h uninterrupted steps ahead and the initial position unknown, the exact number of labels needed to forecast the displayed sequence is **min(g, h+1)**. Store the number of unchanged steps remaining, capped at h. Two positions with different capped values disagree on the first departure visible to the later position. [`single_handoff`](KeepGoing.lean)

**A chain of handoffs.** Start at the known beginning of the run. A deterministic worker gets c steps per block. Each block receives the same public reading until exit. The worker must identify the first block that reaches or passes the change. Its only other input is one of m saved labels. This includes the initial label. There is no separate clock, transcript, special first call or new input.

The exact condition is **m × c ≥ g**. There are ceil(g/c) pre-exit block starts. If two carry the same label, every later response from those points repeats. The final crossing would have to be announced too early on one run. Counting block starts suffices. [`clock_price` and `cadence`](KeepGoing.lean)

| Steps per worker | Required labels from 17 to 31 | Fixed-width bits |
| ---: | ---: | ---: |
| 1 | 14 | 4 |
| 2 | 7 | 3 |
| 3 | 5 | 3 |
| 4 | 4 | 2 |
| 6 | 3 | 2 |
| 7 | 2 | 1 |
| 14 | 1 | 0 |

A seven-step worker with a one-bit label can resume at 24 and finish at 31. Without that label, going back to 17 loses the whole first block. A passive observer keeping the actual position can check after every step. For any sequence of block lengths individually shorter than the gap, repeatedly snapping back to the last joint hit strands the counter. This remains true however large their sum becomes. [`passive` and `stranded`](KeepGoing.lean)

A related limit applies even if the worker is allowed to stay silent. With a deterministic update on m labels, if there is no signal in the first m calls then there can never be a first signal. Silence may avoid a premature claim and still miss the crossing. [`no_late_signal`](KeepGoing.lean)

**No universal fixed budget.** At every positive count depth there are flat stretches longer than any chosen bound. The consecutive numbers N!+2 through N!+N each have a proper divisor. All positive count depths are constant there. The proof supplies a true start of the run and proves eventual change using unboundedness of each iterated prime count. Thus any fixed label budget and fixed positive cadence fails somewhere in this model. An exact record of all future readings from arbitrary starting positions must distinguish every different integer. This is lossless in information, with no prescribed representation. [`wide_gap`, `no_fixed_clock` and `exact_position`](KeepGoing.lean)

## Thirteen fours

One worker moved thirteen times. Another moved twelve times and the last report was delivered twice. Both transcripts are thirteen fours. The next real step yields five for one and four for the other. With a complete exactly-once log, counting the entries can supply a clock outside the worker. There is a cost to that log, and the delivery assumption matters.

Suppose the true counter starts at zero. Each delivery advances it by some unknown amount from 0 through J. The source sees that counter and attaches a marker. The receiver gets the ordered marker history and knows the initial marker. To recover **every increment**, the exact alphabet size is **J+1**. Use the counter modulo J+1 and take successive modular differences. The first delivery alone has J+1 possible increments, proving necessity. With only repeats and single advances, one bit suffices. When two steps are possible too, an unchanged parity bit can mean a duplicate or a two-step advance. [`Echo.price`](Echo.lean)

These markers assume faithful ordered delivery within the stated bound. They do not authenticate a sender, establish the origin of a report, or guarantee recovery after arbitrary omissions. A one-bit marker per message and one bit of total restart memory are different budgets.

## The same news at two desks

Both histories have the same two original sources S1 and S3. A and B agree. B also used S2, whose origin is unresolved. All seven fields of the released checker's initial tool result are identical. In the complete exported receipts, the source graphs differ.

| History | A uses | B uses | New evidence | Second matching check |
| --- | --- | --- | --- | --- |
| Left | S1 | S3, S2 | S2 used S1 | No. A and B share S1. |
| Right | S3 | S1, S2 | S2 used S1 | Yes. B repeats its own source. A uses a separate one. |

That is a concrete failure of retaining only the answer. The full receipts preserve the graph needed for this update. The original CLEAN PEACHES 0.1.0 offline checker recomputed all four files.

I chose 17 movable roots for a larger controlled example. Each belongs to exactly one side. Three folders per desk keep every link below the existing fan-in limit. Each folder has its own permanent root. B also has one unresolved source. The only allowed update resolves that source to one of the 17 roots. The second check fails precisely when the named root was on A's side.

Every initial answer is the same. The 17 future yes/no answers recover the entire assignment, one root at a time. Therefore a reader prepared for **any one** of those later disclosures needs 17 bits for this family. For a single named root known in advance, one membership bit suffices. Lean proves the abstract binary-choice bound for every k. In a separate run of the CLEAN 0.1.0 graph checker, 131,072 initial assignments and 2,228,224 follow-up disclosures realized this bound. The included replay covers the abstract bound and four illustrative graphs. This is not a universal size for CLEAN receipts.

## Unresolved

Which distinctions would change the next real action in a longer research handoff? The permitted action set and independent sources of progress matter. In particular, an agent might consult a journal, inspect an artifact or receive new evidence. The deterministic state bound does not by itself measure an AI's behavior. A useful next comparison would hold the task fixed and vary which of those sources the next reader can actually use.
