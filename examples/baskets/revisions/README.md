# Same words, later offer

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Try the quote](index.html) · [Proof map](MAP.md) · [Lean](lean/LaterOffer.lean) · [Rocq](rocq/LaterOffer.v) · [Rust](rust/offer.rs)

## Human notes

Chris wanted a business question a mathematician could challenge and a place for Rust when running a program can expose something else. The question arose from a change of agreement in *One test, two names*.

## An old yes arrives

Monday’s quote for thirty brackets is $2,400. Tuesday’s is $2,550. Today it goes back to $2,400. The buyer’s message says yes to the first price. The supplier says yes today.

Comparing the listed terms gives a match. Checking approval of **this exact issuance** requires another distinction. The reader knows the current quote. An old message carries its terms and a small mark. The reader does not have a trusted timestamp, a separate copy of the issuance number or a still-open session.

| Issue | Terms | Revision parity | Earlier occurrences of these terms, modulo two |
| --- | --- | ---: | ---: |
| Monday | A | 0 | 0 |
| Tuesday | B | 1 | 0 |
| Today | A | 0 | 1 |

Both A's carry the same revision bit. A record from Monday could be mistaken for one from today. Counting appearances of **A** instead distinguishes them. This is a synthetic exercise about record identity. It assigns no authority, legal meaning or obligation to a yes.

## The exact price

Fix one ordered stream of n issuances, one agreed equality test for the terms, and a guaranteed maximum age of d revision steps. At step j the reader may receive a genuine record from any i with 0 ≤ i ≤ j < n and j − i ≤ d. Older and future records are outside this question. The two sides use the same stream and marking rule.

Look at every window of up to d + 1 positions. Let K be the largest number of occurrences of **one** wording in **one** such window. A zero-length stream has K = 0.

**K distinct marks are necessary and sufficient for exact recognition.** With K ≥ 1 the extra fixed width is the least b with 2^b ≥ K. The quote text, register identity and delivery evidence are separate inputs.

- Necessity. Any two equal texts in that window could be the earlier and current issues. If their marks agree, the reader would have to give two different answers to the very same input, including the current issue number. Those K occurrences need K different marks.
- Construction. Choose a capacity k ≥ K. Mark the next offer by the number of prior appearances of that wording, modulo k. Two equal texts within range have ranks differing by at least one and less than k. Their marks differ. This printer has to know the capacity in advance, but never needs a future offer. With a fixed budget a program can refuse the first issuance that exceeds it.

The theorem permits any reader, including one that knows the full stream. It does not assume a particular comparison is optimal. It proves that comparing terms and marks suffices exactly when any reader can succeed on this input.

## What if the printer remembers nothing?

Suppose a single printer sees just the current position and wording, and must work on **every** stream where each wording appears at most twice. Its rule is fixed before it sees the stream. Then it needs min(n, d+1) marks.

Pick two positions in the first min(n, d+1) places. Put the same quote there and give every other position fresh terms. The printer must give that quote different marks at those positions. The same argument works for every pair with the same printer. Marking positions modulo the allowed capacity attains the bound.

With history, two marks suffice for the whole class. If n ≥ 2 and d ≥ 1, two consecutive equal quotes show that one mark cannot suffice. This gives a strict difference even though neither printer needs a prediction.

| Seventeen issuances with d = 16 | Extra marks | Bits per returned record |
| --- | ---: | ---: |
| All terms unique, known stream | 1 | 0 |
| Each wording at most twice, history available | 2 | 1 |
| Same promise, one universal printer with no history | 17 | 5 |
| All terms identical | 17 | 5 |

## What Rust adds

Run the [executable checks](check.py) with --rust. A live Rust session can distinguish two invocations even when they contain identical marks. The sample uses an invariant lifetime, two role types and a consumed approval. Three intentional compile failures cover mixing two scopes, using two buyer tokens and spending the same token twice. The host still has to decide which people are allowed to provide inputs. A call can mint more than one token.

A lifetime is absent from the saved mark. In this experiment a buyer-only record and a completed pair both project to exactly the same two fields. The saved mark retains an issuance distinction under its assumptions. It cannot also stand in for an authorization record. The executable controls deliberately restart the issuer and deliberately violate the age promise. Supplying a false assurance allows a false match. The conservative reader returns unresolved when the host does not supply those conditions.

The checker is a teaching implementation. It is not a signature system, transaction processor, compiler verification or claim about a real settlement.

## Replay

Extract the complete folder. Open index.html offline. The proof sources and dependencies are included. With the tools in [the map](MAP.md) available, run here.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B check.py --rust
python3 -B crosscheck.py
~~~

## Unresolved

The one-bit receipt saves space by using private history. How much private memory is unavoidable even for a stream in which no wording occurs more than twice?
