# One visitor at 415

[OneVisitor.lean](OneVisitor.lean) runs with plain Lean 4.
No project, network or local recording is needed.

```sh
lean --run OneVisitor.lean
lean --run OneVisitor.lean 137
```

## What the receiver sees

Both starts send the same 249 shortcut parities. That means the same
sequence of odd or even **inputs**, with a halving folded into each
odd update. The actual numbers along the two paths differ.

The question is about other paths. Can **any** smaller checkpoint
reach a shared value by ordinary step 415 on the original path?
The checkpoint must be 5 modulo 12. It gets its own clock with
as many halvings as needed, but it may spend at most six more odd
moves than the original has spent at their meeting.

| Next input parity | What can be said by step 415? |
| --- | --- |
| Odd | Every smaller checkpoint misses at this allowance. Later times remain open here. |
| Even | The first meeting is exactly at 415. One smaller checkpoint qualifies. It takes 430 ordinary steps. |

At the meeting the original has spent 166 odd moves and the partner
172. The difference is six. Allow five and there is no meeting by
415 on either side.

## What the extra bit buys

The fixed prefix leaves the receiver unable to answer. One bit of
the index tells the arms apart. Equivalently, send the parity of
the next input. The [decoder proof](proofs/OneVisitorProof.lean) establishes
the correspondence and checks both branches using the Lean PEACHES
[layer](../../CleanPeaches/Translation/Permits.lean).

The domain consists of two specific arithmetic progressions.
If the original starting number is available, its index recovers
the answer. The missing bit matters when the receiver keeps the
parity prefix alone.

The program prints the actual starts and walks the positive witness.
The exclusion and uniqueness statements use the companion proofs.
[Proof replay](README.md#optional-proof-replay)
· [Earlier question about meeting prices](MEETING-PRICE.md).

[Collatz argument](https://github.com/Grativy6/lean-collatz/blob/99b18d4fede457d30489e73629d66762ce2a471f/docs/FIRST-415.md) · [All clock examples](README.md)
