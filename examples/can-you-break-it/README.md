# Can You Break It?

**Workshop 48 · Christopher D. Pang with Hearthline · 22 December 2026**

[Experiment](index.html) · [Chapter](Can-You-Break-It.pdf) · [Lean proof](BreakIt.lean) · [Replay](#replay) · [All experiments](../index.html)

> the metal speaks for itself.
>
> — Christopher D. Pang

[Download the offline workshop](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/can-you-break-it/index.html` in a browser. [The chapter](Can-You-Break-It.pdf) has nine places to type or write by hand. The last page gives you 72 and a place to go after your own rule. Save the PDF and open it in a form-capable reader to keep your notes.

## Start with a miss

Load 49. Try 2, 3 and 5. Save the record before trying 7. If all you kept were the word **idk**, you could have produced the same report without touching the number.

| Can you split this piece? | What to bring back |
| --- | --- |
| Yes | Two factors, each at least two, whose product is the piece. |
| No | A reason that covers every allowed split. Here every prime whose square fits was checked and missed. |
| idk | Keep what you tried, the results, and what is still open. A blank page can carry the same verdict. |

The three-way Lean report models a checklist. Each mark records a required prime test on the current number. A hit gives **yes**, a finished list without a hit gives **no**, and every other list gives **idk**. A miss alone rules out only that divisor. For 2 and 3 the required list is empty, so the bound already settles the question.

The bench also accepts direct split witnesses like 42 = 6 × 7. It records the success and puts the children on the tray immediately. Their checklists start fresh. Extra trials, like trying 1, appear in the log without counting as required checks. Positions are one-based, left to right, immediately before each try. **Save record** exports the current bench as text. Undo removes the previous try. Loading another number or refreshing resets the bench.

One additional bit beside the verdict is necessary in the worst case and sufficient to preserve the single fact that a required check ran. This assumes faithful marks. The bit alone cannot establish who ran a test, which divisor they tried or whether they reported the result honestly.

## Try breaking the argument

1. **Two kinds of idk.** Test 2, 3 and 5 on both 47 and 49. The verdicts differ. Now test 7. A strict square cutoff would have missed the only proper divisor of 49.
2. **Catch the swap.** The seven displays of 24 are distinct, even after sorting. Only transitions 1, 4 and 6 are individually valid. A continuous route is 24 → 4 × 6 → 2 × 2 × 6 → 2 × 2 × 2 × 3.
3. **The trickier jump.** The move 3 × 8 → 2 × 2 × 6 preserves the product and adds one piece. Neither old piece survives. To check a genuine split, match all but one old piece, including repetitions. Exactly two replacements must remain. Equal products then force them to multiply to the old piece.
4. **Two per band.** Choose 128–255 and select 240. Cycle through 202 routes. Each takes five splits and ends with 2 × 2 × 2 × 2 × 3 × 5. Routes are sequences of sorted trays. Exchanging identical pieces or reordering the same tray creates no extra route.

## What the count buys

With k pieces at least two and product n, we have 2^k ≤ n. For n at least two, starting at one piece gives at most floor(log₂ n) − 1 successful splits. Repeating a missed test can run all evening. If a rule merely preserves the product, 24 and 2 × 12 can alternate forever. Increasing the piece count at every move restores the finite bound, even for the trickier jump.

Every genuine split reduces the remaining room by one. Induction on that room proves that every legal tray admits a finish. When no split is possible, every piece is prime. Euclid’s lemma gives uniqueness up to order, retaining repeated primes. A product with r prime factors, counted with repetitions, has exactly r − k splits remaining from a sound tray of k pieces. The convention for 1 is an empty product. The experiment starts at 2.

For j ≥ 1, exactly two numbers in the band from 2^j through 2^(j+1) − 1 can reach j pieces. They are 2^j and 3 × 2^(j−1). At the opposite extreme, the bound has at least m unused slots on 9^m.

## Where to look in Lean

[BreakIt.lean](BreakIt.lean) imports only Std. The following names are relative to the BreakIt namespace.

| Claim | Theorems |
| --- | --- |
| A proposed uniform bound works exactly when a decreasing whole-number label exists on reachable states | Rank.local_budget_iff, Rank.longest_le_from |
| Prime checks suffice, including the square boundary | Witness.prime_tests_iff, Witness.square_trap |
| Count every successful split and justify stopping | Shop.from_one, Shop.countdown, Shop.at_rest, Shop.finish, Shop.existence |
| Same factors, same multiplicities, exact remaining length | Prime.euclid, unique, same_multiplicity, Shop.same_finish, Shop.exact_budget |
| The two full trays in every band and unbounded spare room | Ceiling.two_starts, Ceiling.slack, Ceiling.forty_two |
| The record, one extra bit, and the link to a real move | Report.idk_iff, Report.needs_two_marks, Report.one_bit_suffices, certified_yes, certified_no |
| Six transitions and the stronger counterfeit | Attack.verdicts, Attack.counterfeit, Attack.arbitrarily_long, growth_is_weaker, weaker_rule_still_bounded, untouched_iff |

## Replay

With Lean 4.24.0, Python 3.8 or newer and a POSIX shell, run these from the repository root. The Lean version is pinned in lean-toolchain. Once installed, the checks use no network or external packages.

```sh
sha256sum -c checkpoints/can-you-break-it.sources.sha256
sh examples/can-you-break-it/check.sh
python3 -B examples/can-you-break-it/controls.py --details
```

The checksum command is optional. The last command prints the counts per starting number.

The source has 69 public theorem statements. The check compiles with warnings treated as errors. [Audit.lean](Audit.lean) replays all 239 declarations into a fresh Init and Std environment using Lean’s own kernel. It checks 154 theorem declarations including generated lemmas. The only axiom dependencies found were propext, Classical.choice and Quot.sound. See [Verification.txt](Verification.txt) for the captured run.

[controls.py](controls.py) separately enumerates all starting numbers from 2 through 256. It checks 1,243 sorted trays, 1,907 split edges, 1,904 complete routes and 8,588 partial checklists. Those counts describe the finite experiment. Lean proves the general statements. The HTML and PDF are teaching materials outside the formal proof.
