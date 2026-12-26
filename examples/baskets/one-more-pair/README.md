# Leave one more pair

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Explore the matrix](index.html) · [Proof map](MAP.md) · [Shared contract](common/ChoicePair.terms) · [Rust](rust/choice.rs)

## Human notes

Two businesses publicly check whether any changed term is one the buyer relies on. Can they stop a listener from learning the exact pair of lists behind **every clear conversation**? What if the buyer’s list or the supplier’s list is empty?

The earlier balanced plan leaves many possibilities on one chosen input. Elsewhere it can identify both lists. We want a worst-case guarantee over all clear results.

**At least two possible input pairs behind every clear transcript is achievable exactly when n ≥ 2 and the worst-case bit budget is at least n + 1.** This is the same worst-case length as an ordinary exact public check on positive n. It answers a question about possible input pairs. One party’s list can still be fully exposed.

## Reproduce the surprise

On two terms, pick the full supplier list 11 against the empty buyer 00. In the direct plan only one pair produces that public answer. Try pairing opposites. The same public bits 01 can now come from either 11 against 00 or 00 against 00. The buyer is identifiable in both explanations.

Choose one term instead. There are three clear pairs. The middle pair (0,0) could share its path with either (1,0) or (0,1). It cannot do both. A shared path for those extremes also admits (1,1), a conflict. In any exact protocol at least one clear result will identify both lists in this one-term case.

## The construction

Use the earlier public binary tree model. Only the n declared coordinates of each input may affect the public path. At each step only one party speaks, using its own list and the exchange so far. The parties know the fixed protocol, including when to stop. It must decide correctly on every pair.

The supplier picks the highest numbered bit as its reference. For each of the remaining n−1 bits, in descending order, it says whether that bit differs from the reference. Every list and its bitwise complement have the same opening.

**If any difference appears**, the list is mixed. The supplier sends the reference bit. The buyer can reconstruct the supplier list and answers the overlap question. A mixed supplier list leaves at least one term unselected. In a clear pair, changing the buyer’s flag for that term keeps the conversation identical.

**If no difference appears**, the supplier selected either nothing or everything. The buyer says whether its own list is empty.

- If empty, both possible supplier lists work. Stop with a clear verdict after n bits.
- Otherwise, ask whether the supplier list is empty. A clear result here allows every nonempty buyer list. When n ≥ 2 there are at least three such lists.

Every other path costs n+1 bits. Zero terms give only one possible input pair. The one-term impossibility above and the communication lower bound for positive n complete the converse.

## The stronger promise that fails

For the full supplier list versus an empty buyer list, any other pair with that path must have the buyer empty. Recombine the full supplier with the proposed buyer. Any selection by that buyer creates a conflict. The mirror case forces the supplier empty. The formal LimitLaw gives both directions.

So it is possible to protect ambiguity about the pair without guaranteeing ambiguity about either particular party on every clean input. Calling that result “both sides keep their lists private” would overstate the guarantee.

## Executable witness

Compile the simulator below. Enter the number of terms followed by two decimal masks. The first output column is the public exchange. Next comes the verdict. For clear inputs a separate debugging witness gives alternative supplier and buyer masks, or “alone” in the exceptional one-term case. Never include that debugging output when measuring what a listener sees from the public exchange alone.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/choice.rs -o "$scratch/choice"
printf '2 3 0\n2 0 0\n1 0 1\n3 5 2\n' | "$scratch/choice"
~~~

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

## Unresolved

For three terms, a small protocol search suggests that longer conversations could leave at least **three** choices for every clear result. Two is the guaranteed floor of this construction. How many extra messages buy that third possibility?
