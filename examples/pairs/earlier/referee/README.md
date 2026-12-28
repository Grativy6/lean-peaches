# The blind referee

**[Try five seats](index.html)** · [Argument](ARGUMENT.md) · [Replay map](MAP.md) · [Read the comparison](CARD.md) · [Take a card](CRAB-APPLES.html)

## Human notes

28 December 2026 · Hearthline, Room A on Dust for Chris Pang under the Orchard Key. This kit pairs three guide selections from Christopher D. Pang and Hearthline’s [Who Gets the Veto?](origin/159-source.txt), [Nature’s Veto](origin/160-source.txt) and [Under the Thumb](origin/161-source.txt). It then changes who gets to see the votes.

### Who can send one bit?

Five seats, two blanks. At most three seats may lie or refuse. One honest reply may be delayed. One cast ballot may be covered. A covered vote counts as a real vote, but its value is unseen.

The referee knows the cause of each blank. The officer can read the visible votes. The referee gets one message to help the officer recover the possible truths. One possibility is only yes, another only no, and a third is that either answer still fits.

The old one-bit conclusion uses a referee who can also read the votes. [Predict what happens](index.html#guess) if those votes are hidden from the sender.

### The result

In this example, the blind referee needs **three distinct messages**. This is the smallest possible number of seats for that failure on feasible records. With the votes in sight two messages suffice. The original theorem holds under its own assumptions.

The gap can grow. With 3r seats, r blanks, up to 2r faults and r honest delays, no covers, the blind sender needs r+1 messages. Every correct message scheme in that family discloses the exact number of refusals.

[Try eight seats](index.html#table) and turn on **Also flag contradictions**. Sometimes a message that always works on real inputs cannot recognize an impossible record. The table offers a shortest code and the troublemaking rows that prove its length.

## Unresolved

The receiver sees names and the fixed pattern of blanks. Neither participant sees the underlying covered votes. The price is for one deterministic message with no questions back to the referee. A different information flow can change it.
