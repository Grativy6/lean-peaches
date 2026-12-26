# Room for both sides

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Try the tradeoff](index.html) · [Proof map](MAP.md) · [Common terms](common/Balance.terms) · [Rust simulation](rust/checklists.rs)

## Human notes

A supplier and a buyer confirm that no changed term is on the buyer’s list of requirements. A public listener gets the full exchange. Could the two parties leave that listener with at least three plausible supplier lists and at least five plausible buyer lists?

In this example the actual lists are empty and the listener is **not told that**. The plan has to answer correctly on every possible input. With four terms the combined target looks modest. There are only 15 requested pairs and room for 16 pairs behind one clear observation. Try every split in the display. None works. Add a fifth term.

## Exact tradeoff

Count distinct selections among n terms. Let r and s be the requested numbers of alternatives for the supplier and buyer, including the actual lists. A compatible selection may be paired with any possible list on the other side.

**A split exists exactly when an integer k between 0 and n satisfies both r ≤ 2^k and s ≤ 2^(n−k).** For positive targets this is equivalent to adding the two separately rounded bit widths and testing whether their sum is at most n. Either target may be one. The formal version also permits asking for zero alternatives.

- Necessity holds for every clear transcript of every exact deterministic public plan, regardless of depth.
- For any split that fits, a plan attains the targets on the empty pair. Its worst case uses n + 1 bits. The earlier communication bound shows this is optimal for positive n. A constant plan suffices when there are no terms.
- This is an existence result for a chosen case. It gives no minimum number of alternatives behind every possible conversation. The same plan can completely reveal one list on another input.

## Why adding the two widths is necessary

For a fixed clear transcript, consider all supplier lists that could have produced it. Color each term that appears anywhere on those lists green. Do the same with gold on the buyer side.

The public binary conversation determines a rectangle of inputs. A compatible supplier and compatible buyer can always be combined without changing the transcript. If one term had both colors, combining the two witnesses would yield an overlap behind a clear observation. An exact plan rules that out.

A selection on k green positions needs at most k bits to distinguish. The proof actually packs the varying coordinates and checks that they recover the selection among the chosen alternatives. Therefore at most 2^k supplier lists fit, and at most 2^(n−k) buyer lists can fit. The proof permits unused positions.

## How to reach the bound

Reserve k low positions for variation on the supplier side. The supplier sends the other n−k flags first, highest index first.

1. If any opening flag is set, the supplier sends the remaining flags. The buyer replies after checking all n.
2. If the opening flags are all zero, the buyer sends its k low flags. The supplier checks them and replies. The high positions were already clear.

When the lists are empty the transcript consists of n zeros and a final 1. All supplier assignments on the k low positions and all buyer assignments on the n−k high positions give that very same exchange. The other flags in those assignments are zero. This is the switched plan previously exercised in *What did the yes reveal?* It now has its own proofs.

| Desired supplier lists | Desired buyer lists | Required terms | Why |
| ---: | ---: | ---: | --- |
| 3 | 5 | 5 | 2 + 3 |
| 8 | 8 | 6 | 3 + 3 |
| 512 | 256 | 17 | 9 + 8 |
| 257 | 257 | 18 | 9 + 9 |

A planner using only the product of the two targets would accept both 3 × 5 on four terms and 257 × 257 on seventeen. Both promises fail. Seventeen terms can leave 256 choices to each, or double the choices for one side if the other stays at 256.

## Reproduce it

Use only fictional data. The unchanged Rust simulator expects four decimal numbers per line. These give n, supplier mask, buyer mask and the number of supplier opening flags. The middle response column is the switched plan. The two other columns show the direct plan and the verdict. For the largest example, both lines below give the same switched transcript. The second pair uses all nine free supplier positions and all eight free buyer positions.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/checklists.rs -o "$scratch/lists"
printf '17 0 0 8\n17 511 130560 8\n' | "$scratch/lists"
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

A larger set of possible inputs need not imply low practical identifiability. These counts supply no probability distribution and assume a listener without extra evidence. Can the parties offer a comparable tradeoff on every clear input, including where the lists cover all terms between them?
