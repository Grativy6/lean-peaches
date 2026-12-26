# Who can spend the receipt?

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Open the offices](index.html) · [Proof map](MAP.md) · [Common statements](common/Retired.terms) · [Rust](rust/desks.rs)

## Human notes

An office has permanently given up unused checks. Two other offices receive confirmations independently. Both know the same rule for reallocating the retired capacity. If the rule balances exactly whenever they have identical evidence, can they safely act on their own copies?

Try **Give it back**. Every matched view works. When only one retirement is visible, A gets that unit. When both become visible, B gets both and A’s allowance returns to zero. If B learns about the second retirement before A, A can still grant one and B can grant two. The combined promise is three checks on the evidence of two.

Switch to **A takes the first**. Now A’s allowance remains one after the second receipt arrives. All matched views still balance, and every pair of views is safe.

## What the policy promises

Fix n distinct retirement IDs. A retirement permanently removes one genuinely unused unit from the earlier office. Receiving an additional copy of its receipt adds nothing. A and B see sets X and Y of confirmed retirements, each possibly delayed. The real retired set R contains both. Either office can see any subset of R.

The rule gives two nonnegative integer ceilings a and b. At a shared view S it must use every available unit, so a(S) + b(S) = |S|. Each office works from its own view. Earlier spending counts against its ceiling. A newly received message never creates a separate additional payment of the total displayed.

## Necessary and sufficient

**Each ceiling must be nondecreasing when more receipts become visible.**

If the ceiling for A falls from X to a larger set R, let A keep the stale view X while B sees R. A and B can issue more than |R|. The same reasoning applies to B. Conversely both ceilings at their delayed views are bounded by the fully informed ceilings. Those sum to the retired total.

Starting from just A’s policy, B’s policy is forced to be |S| − a(S). It works exactly when A starts at zero and, for every inclusion X in S, its increase is between zero and |S| − |X|. One new receipt gives exactly two possibilities. Either A gains one or B gains one.

This does not require each receipt to belong permanently to one desk. With two receipts, A can take the first available unit regardless of its label. With either single receipt A gets one. A fixed assignment would therefore give both receipts to A, contradicting A’s cap of one.

## The sharp evidence window

For particular views X and Y the combined allowance always satisfies

**|X ∩ Y| ≤ a(X) + b(Y) ≤ |X ∪ Y|.**

The two desks see at least their common evidence. They each see at most their union. Apply monotonicity and exactness at those two shared views. Each bound is achievable. For the upper endpoint, an example fixed policy gives A the IDs in X and B the rest. For the lower endpoint, reverse that assignment. These are witnesses for a particular pair of views. Choosing policy in the middle of a real transaction would require another agreement.

## How many rules survive?

| Distinct units | Safe policies with exact shared views |
| ---: | ---: |
| 0 | 1 |
| 1 | 2 |
| 2 | 6 |
| 3 | 38 |
| 4 | 990 |
| 5 | 395,094 |

These are finite counts of tables indexed by subsets of the n named receipts. The Rust enumerator visits a state after all of its one-receipt predecessors. It accepts only values that stay put or grow by one relative to every predecessor. Python also tests the actual safety condition for every whole policy through n = 3. At n = 2, six of the twelve exactly balancing tables fail when the two desks disagree. The six safe ones are available in the exercise.

## Try it

Each view command takes a number of distinct units, a policy, a parameter and a delivery sequence. A colon separates the desk and the zero-based ID in a message. The output columns give A, B, intersection and union. Reserve takes a quantity cap. Owner takes an ID bitmap. Bad implements the control described above. Count returns a histogram grouped by A’s final ceiling.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/desks.rs -o "$scratch/desks"
printf 'view 2 bad 0 A:0 B:0 B:1\nview 2 reserve 1 A:0 A:0 B:0 B:1\ncount 5\n' | "$scratch/desks"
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

The counted tables form a cube of possible evidence states. Can an independent characterization reproduce these numbers? The proof assumes truthful permanent retirements, correct set membership and one common policy throughout. It does not establish whether an earlier entitlement was actually released.
