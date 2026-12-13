# Do we need another bit?

[Open the card viewer](VisitCard.html) · [Run with plain Lean](VisitCard.lean) · [Proof of the classification](proofs/VisitCardProof.lean) · [Replay](README.md#optional-proof-replay)

A card tells us two remainders of an original Collatz start. The first is modulo 3¹³, or 1,594,323. The second is modulo 8. Our question is precise.

**Does the target first meet a qualifying smaller visitor at step five or six?**

An ordinary odd update and the following halving take separate ticks. Both starts must leave remainder 5 modulo 12. The smaller visitor may use up to twelve more odd updates than the target by the time they meet. Its own clock can be different.

## Card 01

| Start | Modulo 1,594,323 | Modulo 8 | First target tick | A visitor | Visitor tick |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4,742,141 | 1,553,495 | 5 | **5** | 4,678,313 | 36 |
| 476,661,749 | 1,553,495 | 5 | **7** | 334,774,781 | 22 |

In the starting cases, either answer fits. Both starts are checkpoints. Each is 1 modulo 8, 125 modulo 128 or 2,037 modulo 2,048. The next binary digit would tell these two apart.

Now suppose the sender has already established that the start passed the earlier sieve. The second example is in a family the project already knew how to handle. Every 70,709 + 139,968k meets a smaller visitor 49,661 + 98,304k at ordinary steps seven and 22. This was one of the old routes in `RouteData.lean`.

For this particular card, **every** compatible alternative with the second binary pattern belongs to that excluded family. Under the survival assumption, the first meeting must be at five. The arithmetic on the card never changed. We learned which set of possible starts the card came from.

## All sixteen readings

Before the earlier sieve, exactly 16 distinct cards admit conflicting answers. After the sieve, exactly 15 do. The only card that closes is the one above. Try 65,045 and 5, where both examples remain eligible. For a first visit at six, try 600,638 and 1.

```sh
lean --run VisitCard.lean
lean --run VisitCard.lean --read 1553495 5
lean --run VisitCard.lean --read 65045 5
lean --run VisitCard.lean --read 600638 1
```

The two scopes are the three binary starting cases and the earlier grid of 44,070 parents. Neither the viewer nor the command certifies that a particular hidden start passed that sieve. The reader gives conditional answers on reachable readings. For other readings the answer to the fifth-or-sixth question is negative. Such a start may have met earlier or may need longer.

## Inspect the reasoning

- `one_bit` proves that one extra binary digit suffices in both scopes.
- `yes_iff` and `no_iff` give both directions for a justified yes or no. `open_iff` checks every ambiguous answer using the existing Lean PEACHES `OpenAt` predicate.
- `present` checks actual examples for the two answers. `represented` and `counts` establish the exact set of open cards.
- An older proof about a later meeting can settle a question about an earlier tick.

The portable file needs only Lean 4. The separate proof imports the pinned Collatz source and two public Lean PEACHES modules. No tool permissions or record writes are required to run the card.
