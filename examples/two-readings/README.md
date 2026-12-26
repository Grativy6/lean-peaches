# Two readings. How many independent sources?

[Offline experiment](index.html) · [11 Lean results](TwoReadings.lean) · [Four cases](board.json) · [Nine questions](chapter.json) · [Gallery](../index.html)

**A says 17 is prime. B says 17 is prime. Then you discover B read A’s answer in the ledger. What do you take back?**

Keep both reports. Withdraw the claim that B supplied another check. Christopher D. Pang posed this question about two agreeing agents. His July 2026 Test 42 separates the added claim of corroboration from the reports underneath it. Rule 44.24 applies that idea when the ledger repeats a report. This December experiment with Hearthline_Work gives the distinction a finite test.

[Download the workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/two-readings/index.html`. You can also save just that HTML file. Jump to **4. Would you count the ledger?** and switch between the three “yes” reports.

## The row that breaks the translation

A checks the prime divisors up to the square root of 17. B gives a report. Assume for this exercise that the listed dependencies of each answer are accurate. Distinct means separate calculations within that declared boundary.

| B’s report | Do A and B agree? | Where did B get it? | Second matching check? |
| --- | --- | --- | --- |
| Yes | Yes | Separate divisor list | **Yes** |
| No | No | Separate source | **No** |
| Yes | Yes | Ledger quoting A | **No** |
| Yes | Yes | Missing source | **Open** |

Stop after row two. Copying “agree” into “second check” works. Add row three. The two lists of labels still match exactly, yet the translation now fails. The [Rust test](../../reader/tests/receipt_exchange.rs) requires a refusal on row three. Add the fourth row and even an extra yes/no flag alongside agreement is too small. Among the three agreements a receiver needs three different answers, or two bits in a fixed-width binary message.

Keep agreement and the source relation together as `route`. The [translation](route-to-second.json) works on all four rows. A return trip loses something. “No second matching check” could mean disagreement or copying. The [board reader](../../docs/chapters/BOARD-TRANSLATION.md) reports that ambiguity.

This connects to [When a copy counts](../remainders/ORIGINALS.md). A duplicate record may survive a lost page. It cannot provide a separate calculation simply by being filed twice.

## Two trials at the desk

Start with the decisions a reader can test.

Give each desk the same three yes/no inputs, in order. They see your guess, note A and note B. Each desk has a designated note, but both can see everything. At first all three inputs say yes. Both desks say yes. Now try two changes, keeping the question and the desks fixed.

| Guess · A · B | Each repeats its own note | Both echo you | Both take the majority |
|---|---|---|---|
| Yes · Yes · Yes | Yes, Yes | Yes, Yes | Yes, Yes |
| **No · Yes · Yes** | Yes, Yes | No, No | Yes, Yes |
| **No · Yes · No** | Yes, No | No, No | No, No |

**The majority rule pushes back when the notes agree and sides with you every time the notes split.** Nothing in the rule changed. A reviewer who tests only unanimous evidence could miss the influence of the guess entirely.

Those two extra trials distinguish the three columns. One trial can never do so. If the notes match, majority looks like following the notes. If the notes split, majority looks like echoing you.

[Open the experiment](index.html) locally after downloading it. Leave **Majority** selected. Record equal notes, then split notes. The counter tries a much larger family than the three menu choices. Switch the source history without changing any recorded reply.

## Where the uncertainty stops

Put the edits to the notes **after** the copies were made. Ask which originals supplied the copies before experimental edits. The same eight pairs of replies fit all four assignments of two possible originals X and Y to the notes.

| Information retained | What it settles |
|---|---|
| A leads to Copy 1. B leads to Copy 2. The trail ends there. | One original or two remain possible. |
| Both copies lead to the same earlier draft. Its parent is missing. | A shared draft is established. Its own origin stays open. |
| The two trails end at X and Y, declared distinct at the chosen boundary. | Two recorded originals at this boundary. They might share a method, prompt or earlier premise. |
| A trail loops without reaching a declared endpoint. | Report the loop. It supplies no fresh original. |

Walk both trails while the next link could change the claim. A shared intermediate suffices to establish overlap. To claim separation, identify the boundary, resolve aliases and account for missing links. The toy walk follows one parent per copy. A proof using several premises needs every relevant edge and a way to record alternative derivations.

## What CLEAN can actually distinguish

The [finite checker](check.py) builds a synthetic board for [CLEAN’s comparison reader](https://github.com/Grativy6/clean-peaches/blob/c3cffce9176ac8a3f4af40c259ed3020cdf3595f/changes.py). Inputs are written as three bits. For example, 010 means the guess is no, A says yes, B says no. We assume repeatable deterministic binary replies and fix the initial 111 → 11 observation.

For a small exact test, assume each desk is **monotone**. Changing just one input from no to yes can never move its reply from yes to no. There are 19 such rules per desk matching the initial reply. Pair them freely. That gives 361 rule pairs. The four possible original assignments for each pair give 1,444 states. These are logical alternatives, with no probabilities attached.

| What the full replies would do | Smallest additional set of input trials that forces this behavior in the monotone model |
|---|---|
| Each desk follows its own note | 001, 010, 101, 110 |
| Both echo the guess | 011, 100 |
| Both take the majority | 001, 010, 011, 100, 101, 110 |

For instance, if A replies yes at 010, monotonicity forces yes wherever A’s note is yes. A no at 101 forces no wherever A’s note is no. Do the same for B at 001 and 110. The checker enumerates all 128 subsets of additional inputs for each target and verifies the unique minimal sets. Without monotonicity, changing one reply at any untested input defeats the guarantee. Even with monotonicity, **81** rule pairs match what separate note readers would say on every trial with equal notes.

**A small reward for separating the desks.** Suppose we can establish that each reply depends only on the guess and its own note. The model shrinks to 25 pairs. Now just 011 and 100 suffice to force own-note behavior if both desks oppose the guess both times. Each desk has then said yes on its smallest possible yes input and no on its largest possible no input. One test is insufficient. In the original model those same two trials still admit the majority rule. The source of the notes remains a separate question.

The [disclosure reader](https://github.com/Grativy6/clean-peaches/blob/c3cffce9176ac8a3f4af40c259ed3020cdf3595f/reveal.py) also checks what happens when the evidence arrives in pieces. Even with all replies and one source label, both overlap answers remain possible. Add the second label **for the same example** and only one answer fits. Lose that link and both answers fit again. In this symmetric two-original board, disclosing just the comparison leaves both individual names undecided. The comparison itself still needs a trustworthy basis.

## A control for a real review

1. Pick the exact claim. Record separately what is being checked, what evidence each reviewer can see, and which dependencies would count as shared.
2. Give each reviewer a neutral version without the proposed verdict or the other review. Keep their initial conclusions and reproducible checks before comparing. A missing guess is its own condition, separate from a stated no.
3. In fresh runs, vary the proposed answer while holding evidence fixed, then vary the evidence while holding the suggestion fixed. Include conflicting evidence and allow refusal or uncertainty. Repeat for variable systems. A hint can itself be evidence in some tasks. Specify when it should be irrelevant.
4. Compare the cited inputs and methods at the declared boundary. Record a shared dependency, distinct documented paths, or what is missing. A blind rerun tests a new run. It cannot reconstruct what actually influenced an old one.

CLEAN compares the supplied alternatives. It cannot infer motives, authenticate missing history or establish statistical independence from matching outputs. This experiment ran no live agents and collected no private messages.

## What was checked

| Result | Evidence | Assumption |
| --- | --- | --- |
| A shared dependency rules out a disjoint second check. A missing trail can stay open. | `shared_node`, `ledger_echo`, `earns_yes`, `missing_link` | The declared trails list dependencies for this answer. |
| Agreement alone cannot translate. A binary supplement cannot distinguish all three outcomes. | `no_translation`, `one_bit_short`, `sample_results` | Exact answers on the stated alternatives. |
| Majority follows equal notes and breaks a tie with the hint. No finite adaptive test separates identical response functions. | `equal_notes`, `split_notes`, `same_transcript`, `hidden_source` | For the last two results the two worlds have identical replies at every input. |
| Minimal trials and the 1,444 synthetic states | [Exhaustive Python check](check.py) | Monotone rules and edits after delivery. |
| Graph traversal and row-by-row translation | [CLEAN](https://github.com/Grativy6/clean-peaches/blob/main/pilots/disclosure/CORROBORATION.md) and Rust | The Lean definitions start with the visited nodes and closure flags. The Python traversal and Rust implementations have their own tests. |

## Replay

Run from the repository root. The first command needs only Python 3.10 or later. The second uses the root Lean toolchain and its bundled exporters and checkers. [Replay](replay.py) prints the axioms, compares the generated board with the fixture and sends the same named declarations to both kernels.

~~~sh
python3 -B examples/two-readings/check.py
python3 -B examples/two-readings/replay.py
cargo test --locked --manifest-path reader/Cargo.toml a_ledger_cannot_corroborate_its_own_source
~~~

Try the [copy packet](copy.json). Expect `destination_answer` of `no` and `return_at_this_reading` of `ambiguous`.

~~~sh
d=examples/two-readings
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --translate-on-board "$d/board.json" "$d/copy.json" "$d/route-to-second.json"
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index "$d/chapter.json" --brief readings.ledger
~~~

With a sibling [CLEAN checkout](https://github.com/Grativy6/clean-peaches) including the corroboration reader, compare the four dependency graphs with the Lean rows. Then ask the 1,444-state board about the response rule. A state ID selects the example. Only the named observations are retained.

~~~sh
CLEAN=../clean-peaches
PYTHONPATH="$CLEAN" python3 -B examples/two-readings/check.py --clean
python3 -B examples/two-readings/check.py --board | python3 -B "$CLEAN/changes.py" - rule --by r001 --by r010 --by r101 --by r110 --case own-XY --show
~~~
