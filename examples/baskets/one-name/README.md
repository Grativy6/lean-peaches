# One name, three promises

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Try the register](index.html) · [Proof map](MAP.md) · [Census](common/census/index.json) · [Reader](rust/scope.rs)

## Human notes

A supplier sends “DeskLaw passed.” In our own first seven baskets that name could mean the price of printer memory, the cost of a two-use guard, or the capacity of a redesigned recovery mark. A buyer relying on that label could check a completely valid proof of the wrong thing.

Choose **Three marks**, leave DeskLaw and mark 0 selected, then toggle the later register. The original register answers Quota. Adding one fictional Lamp entry makes the same observation ambiguous. An older reader with no evidence of the change will still answer Quota.

## A real census and a limit on what it means

Count each common header ending in Law in the seven earlier source packages. Include dependencies supplied in each package. Compare their Lean, Rocq and common files with each other and with the recorded source hashes.

| What is counted | Total |
| --- | ---: |
| Appearances of law headers across the packages, including copies | 256 |
| Distinct pairs of defining module and short name | 77 |
| Short names with module erased | 69 |

Of those 69 names, 62 have one owner, six have two and one has three. Under the declared lookup question the unit is a particular named law in the chosen register, counted once across bundled copies. The 77 is neither a count of independent observations nor a claim that no two propositions are equivalent. The register deliberately ends before this eighth basket.

## How much of the name must travel?

Fix a shared register, send the short name, then a mark constant across all names in its defining module. The mark is extra data. Both parties must agree on the register and assignment. Each genuine report must select exactly one correct owner. A missing or ambiguous match receives no owner in our reader.

Connect two different modules when they have any short name in common. A coloring is an assignment giving connected modules different marks. **The exact reader works if and only if the assignment is a coloring.** Necessity follows because a shared name and identical mark give the same reader input. Sufficiency follows by filtering all owners of the name for the displayed mark. The intended module survives and all others are excluded.

Printer, Quota and Palette share DeskLaw, so at least three marks are needed. This assignment works for all 77 laws.

| Mark | Owners |
| --- | --- |
| 0 | Quota, Lamp, LastSpent |
| 1 | RunNames, LaterOffer, Printer |
| 2 | Palette |

That is two fixed-width bits. It takes three bits to send a universally unique module ID for seven modules without using the short name. This comparison excludes the cost of distributing the dictionary, naming the register version and establishing who issued the report. The two-bit mark alone is meaningless without the short name.

## What if the buyer only ever sees two suppliers per number?

For n suppliers, give each pair i < j its own part number (i,j), listed by just those two suppliers. A mark chosen after seeing the part number needs only one bit. Say whether the supplier is the smaller or the larger index. For n ≥ 2 a constant cannot distinguish the two choices.

A **single fixed stamp per supplier** needs exactly n values in this same example. Any two suppliers with the same stamp collide on their shared number. Distinct stamps suffice. No upper bound on the number of owners per part beyond two would explain that gap. The two choices concern how much the mark can depend on.

## Try the reader

Compile the local Rust program in a fresh directory. Marks are seven decimal digits in the module order RunNames, LaterOffer, Printer, Quota, Lamp, Palette, LastSpent. For the order in that list the good assignment reads 1110020.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/scope.rs -o "$scratch/scope"
printf 'read 1110020 DeskLaw 0\nread 0000000 DeskLaw 0\nread 1110020 DeskLaw 3\naudit 1110020\n' | "$scratch/scope"
python3 -B drift.py
~~~

The four answers are Quota.DeskLaw, ambiguous, unknown and zero ambiguous names. The drift check compiles the reader with three input inventories. Duplicating the same owner under another package changes no outcome. Assigning the same name to a different module sharing its mark creates a genuine ambiguity.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

If the earlier seven kits are present in sibling folders, also run **python3 -B snapshot.py**. Alternatively, pass their parent directory as the first argument. The standalone kit contains the frozen dictionary and appearance table. Reconstructing the census from source requires those seven packages.

## Unresolved

A mark does not attest identity, truth or actual performance. A buyer still needs to decide which snapshot applies and which promises matter. What is the least evidence that two parties selected a compatible register before the marked reports arrived?
