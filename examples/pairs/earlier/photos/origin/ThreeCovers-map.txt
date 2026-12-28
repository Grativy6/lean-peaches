# The third photograph · PEAR map

[Experiment](index.html) · [Read the argument](README.md) · [Shared terms](common/ThreeCovers.terms)

## Human notes

25 December 2026. Christopher D. Pang asked Hearthline to take Prompter’s three-visit question through Lean and Rocq. This is a local workshop kit. No public number is assigned.

## Common statements

[Lean](lean/ThreeCovers.lean) · [Rocq](rocq/ThreeCovers.v) · [Check record](results/Verification.txt)

Read the vocabulary before the shared bodies. Indices in the proof start at zero. A world f maps a visit i to a Boolean set of candidate sign positions. Keep d f h intersects all d visits except h. With h = d it keeps all visits. Width counts true positions below m. In the construction Weave, each report excludes its own pair from a common block of 2d+1 positions. In the silent case width bit zero means one covered sign and bit one means two. The sale bit s is half the correction.

| Common law | Statement | Lean line | Rocq line |
| --- | --- | ---: | ---: |
| TestLaw | Test all omissions by odd gaps and the full intersection by uniqueness | 188 | 206 |
| PriceLaw | Each visit requires its own two rivals and must cover the others | 326 | 337 |
| WeaveLaw | A construction attaining both bounds | 402 | 402 |
| SharpLaw | Necessary and sufficient for any positive visit count | 427 | 424 |
| ThreeLaw | Three visits need seven signs and a budget of five | 444 | 439 |
| EightLaw | Eight fit on seventeen, nine cannot | 450 | 447 |
| StraightLaw | One linear interval per visit cannot work for three or more visits | 458 | 467 |
| FlipLaw | Complementary explanations for any two silent widths | 480 | 482 |
| CoinLaw | The three actual photographs determine amount and position | 485 | 491 |
| SubLaw | Every proper selection preserves both possible sales at each stall | 498 | 504 |
| BalanceLaw | Exactly one coin history per requested width pair for each correction | 516 | 517 |
| MatchLaw | Each counted history gives exactly the requested ordered pair | 528 | 529 |

## Ancestry and limits

Both sides import *One Mistake, Two Covers* directly. Compare [its contract](common/TwoCovers.terms), [Lean](lean/pinned/TwoCovers.lean) and [Rocq](rocq/pinned/TwoCovers.v). The new tests use the earlier known_law, unseen_law and read_mask_law. On the Lean side [Bell](lean/pinned/Bell.lean) and [Covers](lean/pinned/Covers.lean) are actual #166 and #167 dependencies from the [published fair](https://github.com/Grativy6/lean-peaches/tree/bfdb56aafa33628f4257514ef1264efa2a7b9ff3/examples/bell-at-the-fair). The Rocq side uses its own earlier parity and reconstruction results. The shared vocabulary and the mathematical approach are common ancestry.

The [verifier](verify.py) compares the bodies of 24 new shared definitions and the 37 inherited ones, including 12 new and 15 prior law statements. It checks the named theorem declarations and the source pins. It checks 16 new Lean results with 55 earlier results, limits reported axioms to propext, Classical.choice and Quot.sound, and sends the same export through leanchecker and lean4lean. Rocq reports all 27 new proofs closed under the global context. rocqchk checks their module with dependencies. Both systems rejected all five altered terms in proof sections.

A shared text can carry the same assumption or mistake into both languages. The test of the wrong ordered pair is an example. This kit makes no claim of a formal equivalence between the underlying logics.

## Independent checks

- [Census](check.py) · [Results](results/Census.txt). Binary sales first, then all seven-sign photo triples, small constructed examples, exact silent coin histories and a width-five count from disjoint rival pairs.
- [What Jo was told](announcement.py) · [Results](results/Audience.txt). All subsets of visits and both announcements on the restricted seven-sign ring.
- [Closed values](crosscheck.py) · [Results](results/Oracle.txt). 101 rows, 1,090 individual values per system by reflexivity. Both reject a same-count wrong witness.
- [The surviving edit](replay_control.py) · [Before](results/First-Test.txt) · [Before and after](results/Control.txt). Rebuild the earlier source text, compare to its archived digests and test the same edit against both versions.

## Unresolved

The general size and interval statements are proved. The counts 42 and 269,892 and the restricted audience table are finite Python checks. The browser is a separate teaching implementation.
