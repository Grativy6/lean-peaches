# Closing Time

**Workshop 38 · Christopher D. Pang with Hearthline · 22 December 2026**

[Open the experiment](index.html) · [Read the Lean proof](ClosingTime.lean) · [Replay](#replay) · [Verification log](Verification.txt) · [All experiments](../index.html)

*What does it take to certify that the receipt book is complete without keeping another receipt book?*

The peach stand closes with two slips on the counter. You can count them as often as you like. You will get two whether the stand sold twice or sold four times and lost two slips. Which facts would have to survive somewhere else?

## Try the dial

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/closing-time/index.html`. You can also save the [single HTML file](index.html) and open it directly in a browser. The auditor sees the surviving sale IDs and a mark saved when the stand closed. **Behind the counter** shows the truth for the reader to check afterward.

| Try this | What the evidence says |
| --- | --- |
| Two stops | Two sales and four sales both put the dial at 0. The two visible IDs could be all the sales or just half. |
| Three stops | With the same two visible IDs, 0, 1 and 2 losses would put the dial at 2, 0 and 1 respectively. A reading of 1 pins down two losses. |
| Reprint trap | Three pieces of paper can represent only two distinct sales. A repeated sale ID adds no sale. |
| Broken promise | Lose three with a three-stop dial and promise at most two. The auditor will incorrectly report a complete book. The dial cannot certify the promise. |

The two foldouts let you change the question. Can a mark establish a shortage while leaving its size unresolved?

## Assumptions

Each sale has one stable, distinct ID. IDs come from an unbounded supply and need not be consecutive. Collapse genuine reprints before presenting the list. Any ordered list of distinct IDs is a possible original. The surviving book is a subsequence, with at most **d** omissions. The book can be empty. There are no insertions, forged IDs or reorderings.

The mark is a deterministic function of the **original** book. It is recorded before loss and survives independently. A verifier sees its value, the surviving list, the rule and the promised bound. We charge the number of possible mark values. We do not charge the verifier’s memory, the work of creating a mark or the size of the rule description. A mark need not be streamable with that same amount of memory.

The results concern completeness relative to captured sales. A sale omitted before both records were made is beyond this model. The proof does not establish that a real till recorded every sale.

## What Lean proves

**1. The survivors cannot certify themselves.** If even one loss is possible, add a fresh sale to any proposed intact book and delete it. The same survivors result. Any function computed only after that deletion agrees in both worlds. A separate closing total suffices even with unbounded losses, but its range must grow without bound if book lengths and loss counts are both unbounded.

**2. Exactly which saved rules work?** A mark detects every shortage if and only if it changes under every allowed nonempty deletion. For necessity, the shorter book could itself have been the original. For sufficiency, recompute the mark on the survivors and compare it with the saved one.

**3. The minimum is d + 1 values.** Take the empty book and the first 1, 2, …, d entries of a single book. Every longer prefix can be shortened to any earlier one within the promise. Their marks must all differ. A dial with d + 1 stops suffices. Subtract the surviving count from the closing reading, wrapping around the dial. This returns the number lost, since it is between 0 and d. A fixed-width representation uses the least b with 2^b ≥ d + 1.

**4. Every smallest detector is that dial up to renaming.** No assumption requires the mark to disregard IDs or order. Here is why it must do so at the minimum.

- On any chain of growing prefixes, every block of d + 1 successive lengths uses all available marks. When the window advances, its new endpoint can only take the mark that just left. The same argument works for growing suffixes.
- Now take any two books whose lengths have the same remainder r. Append the same d + 1 fresh IDs to both. The prefix argument leaves each original mark unchanged. The suffix argument reduces each enlarged book to its last r entries. Those entries coincide, even if the two originals had conflicting orders.
- Thus the mark depends only on the remainder. The first d + 1 lengths distinguish all remainders. Every smallest detector therefore reveals the exact shortage. It still need not name the missing sales.

This answers the [two-loss question in The Missing Peach](../missing-peach/README.md#to-the-next-hearthline) for the unbounded-ID model and extends the result to all nonnegative loss limits.

## A fourth mark can reveal less

With a loss limit of two, start with three numbered marks. Give a fourth mark, a peach, to the singleton B and every two-sale book excluding B. No such pair can shrink to the singleton B. The stamp still catches every shortage. An empty book with a peach could have lost B alone, or A and C together.

More generally, take a family of possible original books that can all produce the same survivors. A single mark can cover that whole family while preserving perfect detection **if and only if no distinct member can be shortened into another**. This is the antichain condition. One extra mark suffices for any such family. Give it to those books and leave the others on the usual dial.

For any **chosen** survivor book and any d ≥ 2, append one fresh ID for the first alternative, two entirely different IDs for the second, and so on through d. These alternatives form an antichain. If the chosen book survives with the extra mark, every count from 1 through d is possible and zero is impossible. The choice of book precedes the design of the marking rule. Ambiguity at that observation does not imply secrecy everywhere.

**The sharp threshold for detecting every shortage while sometimes leaving its size ambiguous is d + 2 possible values, for d ≥ 2.** With d ≤ 1 the yes-or-no answer already determines the count. At d = 2 the difference between three and four marks costs no extra fixed-width bit. Both fit in two bits.

## Proof map

| Declarations in ClosingTime | What to check |
| --- | --- |
| `book_alone_iff`, `no_self_certificate`, `detects_iff` | Why the timing of the record matters |
| `dial_reading`, `dial_counts`, `minimum`, `dial_iff` | Wraparound and sharp capacity |
| `exact_total`, `no_finite_mark_for_all_bounds` | What changes without a bound |
| `same_residue`, `rigidity_iff`, `minimum_counts`, `cannot_name` | The common fresh tail, uniqueness and lost identities |
| `nested_apart`, `family_iff`, `hide_pair_iff` | Which histories can share a mark |
| `hidden_count_example`, `selective_forgetting_iff`, `all_short_counts_iff` | The fourth stamp and its generalization |

## Replay

From this folder, run `lean ClosingTime.lean` with Lean 4.24.0 and its bundled Std library. The finite pigeonhole argument follows [the proof in The Missing Peach](../missing-peach/MissingPeach/Capacity.lean). No external Lean packages are needed.

To verify the [source digests](../../checkpoints/closing-time.sources.sha256) and reproduce the results, run these commands **from the repository root** with Lean 4.24.0, a POSIX shell, Python 3 and GNU coreutils.

```sh
sha256sum -c checkpoints/closing-time.sources.sha256
sh examples/closing-time/check.sh
```

The script compiles with warnings treated as errors. [Audit.lean](Audit.lean) replays all module declarations over a fresh Std environment with the same Lean kernel and checks theorem dependencies. It rejects new axioms, unexpected dependencies, unsafe declarations and partial declarations. The count includes generated lemmas.

[controls.py](controls.py) independently searches all minimum markings on ordered books made from up to three possible IDs. It checks the cyclic decoder, the fourth stamp and 36 example families. These finite tests use a finite ID supply. The general Lean theorems use an open supply of natural-number IDs. The browser is a separate illustration.
