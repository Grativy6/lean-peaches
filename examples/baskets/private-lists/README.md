# What did the yes reveal?

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Open the two offices](index.html) · [Proof map](MAP.md) · [Paired statements](common/Overlap.terms) · [Rust](rust/checklists.rs)

## Human notes

Suppose a supplier changes a few rows in an agreed list. A buyer relies on a few rows in the same list. Neither wants to send over its whole file. They want an exact public answer to one question. Did the supplier leave every row the buyer relies on unchanged?

A clear result says the two declared sets are disjoint. It does not approve a deal. A third party selected by both businesses could see both sets, decide and send a one-bit result. People who hear only that summary are in a different position from someone watching how the businesses computed it.

## Three things to try

The six example terms are synthetic. Select **Empty lists**. All three methods return clear.

| Listener’s evidence | Possible supplier lists | Possible buyer lists | Joint possibilities |
| --- | ---: | ---: | ---: |
| Supplier sends six flags, buyer replies | 1 | 64 | 64 |
| Supplier starts with three zeros, buyer sends the last three flags, supplier replies | 8 | 8 | 64 |
| A service with both lists discloses only “clear” | 64 | 64 | 729 |

The last 729 is 3⁶. Independently at each term, neither side, the supplier alone or the buyer alone can select it. A listener cannot freely recombine every possible supplier list with every possible buyer list and preserve that result. The joint possibilities matter.

To keep the observation **literally the same**, choose Switch sides and Empty lists. Select Packaging, Inspection and Delivery for the supplier and Quantity, Drawing and Finish for the buyer. The public transcript remains 0000001. If the listener knows every term belongs to exactly one side, that particular allocation is now the only compatible one. A listener lacking the extra fact still has 64 pairs. The page displays the extra-fact count separately. These are possibility counts, with no probabilistic prior.

## An exact public exchange

Fix n shared, indexed terms. The two inputs are arbitrary subsets A and B. A predetermined finite binary tree specifies which side speaks after each public history and how the speaker computes its next bit from its own input. The parties can alternate and branch on earlier answers. A leaf has one public verdict. Nothing is transmitted by silence, a clock, selection of a speaker or any other channel. The tree must be right on all pairs. Its cost is the greatest number of transmitted bits along a path. The implementation can prune branches unreachable for every input.

**For positive n the exact worst-case cost is n + 1 bits.** With no terms, a fixed clear leaf costs zero. For 17 terms, 18 bits suffice and 17 cannot suffice.

1. **Recombination.** If (A,B) and (C,D) produce the same public path, then (A,D) also follows it. At each node the speaker sees one of the same inputs with the same previous answers. That gives the same next bit. Interchange the two pairs to get (C,B) as well. The path therefore describes a rectangle of input pairs.
2. **What a clean transcript forces.** From the public rule and the path, form S, the union of all supplier sets compatible with it. Every compatible supplier set lies in S. No compatible buyer set contains a member of S, because recombining it with a supplier that selected that member would yield a conflict on the same clear path. This is a mathematical characterization. Reconstructing it from a large arbitrary tree could be expensive.
3. **The sharp case.** For (A, complement of A) the cut S must be exactly A. Two different such allocations can never produce the same path. An observer who separately knows the inputs are complementary can recover both lists. All 2ⁿ of these allocations return the same one-bit summary.
4. **The extra bit.** There are already at least 2ⁿ clear paths. The full supplier list against the full buyer list needs a conflict path whenever n is positive. A tree of depth n has room for only 2ⁿ paths. Sending all n supplier flags and the buyer’s verdict reaches the bound. The lower bound uses just one conflicting input and does not count all conflict paths.

The extra fact about complementary inputs narrows a listener’s possibilities **after** the exchange. If the protocol itself could assume in advance that the sets were complementary, a clear verdict would cost zero bits. The minimum above requires correctness on arbitrary inputs.

## The practical choice

If a third party may see the complete inputs, agree who that party is and which version and scope it inspects. A short public status and a full internal exchange carry different evidence. A buyer who needs to verify a result independently must ask what information and trust that verification needs. A public log can be useful for replay while also revealing facts neither party expected to publish.

## Executable experiment

The direct plan sends supplier flags from the highest index down to zero and then a verdict bit, 1 for clear. The switched plan opens with k supplier flags. If any is set, the supplier continues and the buyer replies. Otherwise the buyer sends the remaining flags and the supplier replies. Each responding side uses only its own input and received bits. The executable also computes a separate one-bit joint summary with access to both inputs. It simulates both desks locally.

Each request is four nonnegative decimal integers, n, supplier mask, buyer mask and k with 0 ≤ k ≤ n ≤ 17. For a six-term desk the opening row is bit 5. The returned columns are the direct transcript, switched transcript and joint result. The demonstration plans use a redundant reply at n = 0. The theorem separately permits an empty plan.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/checklists.rs -o "$scratch/lists"
printf '6 0 0 3\n6 7 56 3\n6 7 57 3\n' | "$scratch/lists"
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

Is an 8 by 8 set of remaining choices the best balance possible on six empty terms? Both tested public plans also used 127 different transcripts on six terms. Are all 63 conflict transcripts in that count necessary?
