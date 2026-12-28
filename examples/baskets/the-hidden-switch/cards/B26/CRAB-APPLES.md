# B26 companion · The missing orientation

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../MAP.md) · [Record](../../results/rows26.json)

## Can we recover a lost alignment?

43 cuts, 36 direct links. Single changes, indirect links, 4,096 subsets and 32,768 switch patterns.

| Reader | Method |
|---|---|
| [Python](../../scope_check.py) | Walk relative state constraints. Return a conflict cycle or actual assignments. |
| [Rust](../../switch.rs) | Merge two state copies per cut. Count the remaining independent choices. |

**Shared inputs** · Same paired observations, two states and cut identities.

**Match** · 37,676 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

Omit the 15–26 link and the other 35 agreeing links leave 256 alignments. Exactly 128 permit a reader with a state label.

Changing reply 3 in memory must identify its position. The original answer is `open 256 128 no`.

**Boundary** · The 36-link minimum is for the mirror. Counts include global reversals. Input accuracy stays open.

Find ThirtySixLaw in [Links](../../Links.terms)

[Scope reader](../../scope.py) · [Formal replay](../../results/proof.txt) · [Additional controls](../../ENGINEERING.md)

With your shell in the-hidden-switch, run `python3 -B scope_check.py`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`9364233941d2dee27ac13e6e3a418288ba6cde6d70ee2bdab3bccca673e23c30`
