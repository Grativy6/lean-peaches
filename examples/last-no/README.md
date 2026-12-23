# The Last No

**Workshop 45 · Christopher D. Pang with Hearthline · 22 December 2026**

[Experiment](index.html) · [Lean proof](EarnedShelf.lean) · [Replay](#replay) · [All experiments](../index.html)

How much must a robot read before it has earned a book's place on the shelf? Chris fixed the boundaries before reading, then asked what happens when a single occurrence of *gremlin* changes the decision.

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/last-no/index.html`. Choose **Skip to eight** in the default challenge, then open the last page. Compare the nine pages inspected with the five underlined pages that justify the answer. Select **Jump to the gremlin test** to try the same question at character resolution.

## The one word that changes everything

Fix the rule *the book contains at least one standalone lowercase gremlin*. The output is a classification. Any decision about what to do with the book is a separate step.

**Page-level observations.** Suppose a page reports one reliable bit, each occurrence is assigned to a page with boundaries already checked, and every assignment of bits to pages is possible. There is no index or other side information.

| Claim | Smallest evidence on a known book | Worst search cost for a correct reader |
| --- | --- | --- |
| At least one match | One matching page | All n pages can be needed, even with exactly one match |
| No match | All n negative pages | All n pages |

Take the path an exact deterministic reader follows on the all-negative book. Every page has to occur on that path. Otherwise the unread page could be the only match. Now put one match on the last previously unvisited page. The reader gets exactly the same answers until it asks for that page. Its final evidence can be one page even though acquiring it required visiting every page.

In `EarnedShelf.Majority`, see `any_yes_certificate`, `any_no_certificate`, `same_next_query` and `last_positive`. The quantified order is important. Each reader has a hard book. Different readers may have different hard books.

### At character resolution

The following model fixes the text length n. Every hidden character can vary freely. Word characters are ASCII letters, digits and underscore. All other characters and the two ends of the book act as separators. The seven letters are case-sensitive. Page chunks concatenate without adding a space.

* **Yes** is earned exactly when one complete match is witnessed, including both boundaries where they are inside the book. Replace every unobserved character with x. A match that survives this choice must have been fully witnessed.
* **No** is earned exactly when every possible start has at least one observed mismatch, including possible boundary mismatches. Any start without one can be completed into a real occurrence.

For a text of n characters the smallest number of observations that can ever certify absence is

$$
\left\lceil\frac{\max(n-6,0)}{9}\right\rceil.
$$

This is the best case over negative texts. A reader cannot assume it will find these observations in an arbitrary book.

There are max(n − 6, 0) possible starts. Each inspected character can block at most nine, covering seven letter positions and two neighboring boundaries. Starts 1, 10, 19, … have disjoint padded windows, so each such window needs its own observed mismatch. For the matching construction, observe x at text positions 8, 17, 26, …, clipping the last position to n and stopping after the stated number of observations. An x is both a word character and absent from *gremlin*, so every role in the pattern rejects it.

| Length | One way to certify absence | Why |
| --- | --- | --- |
| 6 | No inspection | The word cannot fit |
| 15 | x at position 8 | Seven starts need a letter of gremlin there, two need a separator |
| 16 | x at positions 8 and 16 | Start 10 escapes the first observation |

A page ending in “grem” followed immediately by “lin.” yields a match. A page ending in “gremlin” followed by “s” can lose one. The page-level result applies when a page verdict accounts for this context.

See `EarnedShelf.Gremlin.detect_iff`, `split_hit`, `false_edge`, `yes_iff`, `no_iff`, `no_lower`, `x_blocks`, `best_no_iff` and `middle_x`. The page and character models are separate. The price of reading one bit about a page need not equal the cost of computing that bit.

## What did the robot learn?

In this model learning means **gaining a certainty**. The set of admissible books or worlds shrinks under truthful observations and remains nonempty. No probabilities are required.

A particular fact becomes newly certain exactly when at least one counterexample was possible before and none remains. If all predicates about books are available, gaining some new certainty is equivalent to excluding at least one book. If questions are restricted to a chosen meaning, such as the shelf label, the corresponding event is eliminating at least one possible value of that meaning. Evidence can shift the balance even before this happens.

The first page in the nine-page majority example removes 256 of the 512 possible books. Of the 256 survivors, 163 favor the observed topic and 93 favor the other. The shelf is still open. Here are the counts along the default path.

| Pages seen | Garden candidates | Workshop candidates | Opposite-shelf pairs |
| --- | ---: | ---: | ---: |
| 0 | 256 | 256 | 65,536 |
| 1 | 93 | 163 | 15,159 |
| 8 | 1 | 1 | 1 |
| 9 | 0 | 1 | 0 |

**What kind of “no” is enough?** To earn a specific answer, rule out all its counterexamples. To know that some answer has been settled, rule out every pair of surviving books with different answers. Each singleton settles the shelf by itself. Pooling two singletons from different shelves reopens it. That is why no single fixed forbidden list of individual books can test settledness on every nonempty candidate set when two answers are possible.

Lean also classifies every working test of forbidden ordered pairs. It must flag at least one ordering of each disagreeing pair and no ordering of an agreeing pair.

See `Learning.new_fact_iff`, `learns_iff_excludes`, `learns_about_iff`, `one_exclusion_iff`, `settled_has_no_single_exclusion`, `settled_iff_no_pair`, `all_pair_tests` and `Majority.first_no` under `EarnedShelf`. The proofs concern logical certainty under fixed observations and a specified notion of meaning. Other forms of learning can change degrees of belief without excluding anything.

## When is the whole book required?

* **One book, one rule.** Every rival assigned a different shelf must disagree on some read page. Assuming the text determines placement, a book needs every page precisely when each individual page has a rival matching everywhere else. A smallest proof hits all wrong-shelf differences. A proof can have no removable page yet be longer than a different proof.
* **One plan chosen in advance.** Every page is required precisely when each has a pair of admissible books that differ only there and have opposite verdicts, assuming full observations suffice. The witness book can vary by page.
* **One record for all text-based rules.** Such a record must determine the full observable text. For independently variable binary pages it requires every page. A robot working under one known rule can do better.
* **Context outside the text.** Even the whole book suffices exactly when identical page observations always give the same shelf among allowed worlds. A similarity rule that refers to a changing neighbor can violate this condition.
* **Gaps and overlaps.** If every surviving book has a home, excluding every rival suffices. If each book has at most one home, proving a home excludes its rivals. A book with no home breaks the first inference. Two acceptable homes break the second. No surviving book means inconsistent evidence.

See `Reading.hit_every_rival`, `budget_iff`, `needs_all_iff`, `each_page_has_a_rival`, `fixed_plan_iff`, `all_policies_iff`, `whole_suffices_iff`, `unseen_neighbour` and `Placement.partition_iff` with its counterexamples.

## Similarity and reading order

The closest-match experiment compares a book with two references, one all Garden and one all Workshop. Each page gives one topic vote. The nearer reference matches a majority of the pages.

For a threshold of q yes votes in n independently varying pages, stop when at least q yes votes are visible or at least n − q + 1 no votes are visible. For each nonconstant threshold, every exact deterministic adaptive reader visits all n pages on some book. The matching upper bound scans the n pages. For 2k + 1 pages and majority, every individual book has a shortest certificate of k + 1 pages. Which pages work can depend on the book.

The odd/even rule needs every page on every book. A trusted promise that all votes agree makes one page sufficient for every nonconstant threshold. These are separate trials. The rule or the allowed books change between trials.

For a scoring model with several shelves, each page may contribute signed integer points to each shelf for each of its two readings. Fix the tie policy. A proposed shelf wins on every completion exactly when its smallest possible lead against each rival meets that rival's required margin. With independent unread pages the minimum is attainable by choosing the least favorable contribution on each. Different rivals can have different worst completions.

See `Majority.certificate_iff`, `majority_certificate`, `budget_iff`, `worst_case`, `parity_every_book`, `uniform_iff`, `Scores.two_completions_iff` and `Scores.wins_iff`.

## Replay

With Lean 4.24.0 and Python 3.8 or newer on the path, run from the repository root.

```sh
sha256sum -c checkpoints/last-no.sources.sha256
sh examples/last-no/check.sh
python3 -B examples/last-no/controls.py --details
```

The final command is optional. The standalone source imports Std. The script compiles with warnings as errors, replays the module over fresh Init and Std imports using Lean's kernel, inspects theorem dependencies, and runs separate Python checks for [shelf placement](controls.py) and [word boundaries](gremlin.py). The recorded output is in [Verification.txt](Verification.txt).

The source has 67 public theorem statements. The replay includes private and generated lemmas. The finite checks separately enumerate small response records and compare the character bounds with exhaustive position searches through length 42. The interactive page uses its own enumeration. All three implementations run offline.
