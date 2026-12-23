# Free to Open · Proof map

[Experiment](index.html) · [Guide and replay](README.md) · [Verification](Verification.txt) · [Source digests](../../checkpoints/free-to-open.sources.sha256)

23 December 2026 · Chris Pang and Hearthline. The number 151 identifies the orchard entry. The arrows inside the model stand for strict prerequisites. A link between two pages does not by itself make one a strict prerequisite of the other.

| Question | Inspect |
| --- | --- |
| Does an arrow close a cycle? | [Paths](Paths.lean) · `cut_iff` and `insert_iff`. The existing graph is acyclic. A zero-step return handles self-dependence. |
| Which histories count? | [Scopes](Scopes.lean) · `exactly_one`, `clear_iff_cuts`, `blocked_iff_paths` and `mixed_iff_receipts`. Each scope admits a history. |
| What could the copier have erased? | [Omission](Omission.lean) · `decoder_iff_blocked` needs the original-history rule defined in that file. |
| How many varying links are needed? | [Minimum](Minimum.lean) · `pair_collision_iff` for complementary pairs and `support_lower_bound` for larger families. |
| Can identical link totals hide all three verdicts? | [Orchard](Orchard.lean) · `same_links_three_answers`, `no_linkwise_decoder` and `asks_about_itself`. |
| What survives a later filter? | [Receipt](Receipt.lean) · `tally_correct`, `all_filters_iff` and `one_bit_fails`. Empty input earns no verdict. |

The [driver](verify.py) compiles the six modules and checks the public theorem inventory on Lean 4.37.0-rc1. With `--dual` both proof readers inspect one export. The finite census uses Python. The [browser tests](browser.cjs) use Node, Playwright and Chrome and run from this directory with `node browser.cjs`.

## Scope

A recomputed receipt can confirm consistency with the supplied histories. Who supplied them, whether they were complete and whether a historical dependency actually existed are separate questions.
