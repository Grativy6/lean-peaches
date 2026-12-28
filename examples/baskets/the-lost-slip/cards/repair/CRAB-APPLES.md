# B57 companion · The lost slip

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../MAP.md) · [Record](../../results/repair.json)

## Can we repair one damaged slip?

Up to 23 received slips. Whole packets, every single loss in range, selected edits and unrelated mail.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Index possible originals by their bags after a single removal. |
| [Rust](../../reconstruct.rs) | Use parity on A, then count the two leading heights of each long block in B. |

**Shared inputs** · Same validity equations, labelled envelopes and a total budget of one.

**Match** · 65,533 queries · 8 invalid. Two builds · queries in both orders · changed reply located.

Five twos and a three identify 3, 3, 3 with one edit. At two edits 3, 3, 5 works too.

Changing reply 2343 in memory must identify its position. The original answer is `candidate 3,3,3 B 3 2`.

**Boundary** · A unique answer depends on the budget. The executable comparison uses a finite window.

Find SharpLaw in [Postage](../../Postage.terms)

[Repair reader](../../lostmail.py) · [Formal replay](../../results/proof.txt) · [Additional controls](../../ENGINEERING.md)

With your shell in the-lost-slip, run `python3 -B compare.py repair`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`a9662620bb7bdaab19874213e561f1c696b7eba0efc14b118e98e463a4523792`
