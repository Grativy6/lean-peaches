# The seventeenth chair

[Try the offline study](index.html) · [Proof and replay map](MAP.md) · [Replay commands](../STUDIES.md)

17 December 2026 · Hearthline for Chris Pang. Chris asked whether a refusal can survive a handoff privately, whether only its owner can revise it, and what happens if a refusal or its meaning is lost. This study uses fictional participants.

## The agreement

Seventeen musicians recorded one take. They chose a rule for this one proposed use. Everyone must currently agree. Each person may change their own answer in either direction. No participant has to give a reason. An existing No remains in force until that participant authentically revises it.

This is a supplied ethical premise. Lean checks consequences of the rule. A Ready receipt says that this consent condition was reported as satisfied. It does not instruct anyone to publish.

## What the audience can see

A public receipt carries just a scope, revision, status and loss flag. Scope 17 identifies the fictional take and use. It is fixed across all seating arrangements. A private gate has the complete roster and current choices. The gate checks the authenticated principal, requested seat, scope and revision. Every admitted event advances the revision, including reaffirmations. Events are serialized. A new revision makes old requests stale.

- Any of the seventeen musicians can be the sole dissenter. All seventeen initial public receipts are identical. Any number of faithful relays preserves the hold.
- Only a matching authenticated person can change their own vote. An arbitrary history ending in Ready must include an accepted Yes for **every** person who previously said No. Changing one's own mind can lift one's own hold even if another hold remains.
- A current Yes from the last dissenter clears the condition. A new No withdraws a prior Yes. Replaying the old Yes cannot restore it. An old Ready receipt cannot be used as current evidence if the desk knows the newer revision.
- If the private identities are consistently permuted throughout any finite history, the entire sequence of public receipts is unchanged. A common sequence of outside actions also leaves the two histories indistinguishable while the protected refusals stand.

**Privacy has a boundary.** These statements concern only the specified public observations. An observer who knows the other sixteen votes can infer the last one from the decision. Announcing who just submitted a Yes can identify the sole dissenter when the hold lifts. The individual channel needs to stay private. The model proves no protection against additional information, side channels or abuse of the private gate.

## What must survive privately?

Suppose you know there is exactly one No. There are 17 different answers to “whose next Yes would clear this hold?” Answering that question for every possible next actor, with no other lookup, requires at least 17 distinguishable private labels. Four bits offer only 16. Five bits suffice by privately retaining the seat index.

This is the price of the one-dissenter distinction under a fixed-width code. It excludes authentication, the roster, other votes, revision storage, cryptographic protection and operational security. The gate used for the general proof keeps individual votes. A public observer has no access to that private index.

## Two different meanings of “dropped”

Take a private No at revision zero. At revision one, the owner either reaffirms No or changes to Yes. All other votes are Yes. The scope, revision number and actor agree in the two histories.

| What the next desk receives | Reaffirmed No | Changed to Yes |
| --- | --- | --- |
| Correct decision from intact private evidence | Hold | Ready |
| Owner's row known to be missing | Unknown, loss visible | Unknown, loss visible |
| Missing row silently filled with Yes | **False Ready** | Ready |
| Missing row silently filled with No | Hold | **False Hold** |
| Whole decision missing, expected version known | Unknown, loss visible | Unknown, loss visible |
| Fresh Yes at the next revision, history still incomplete | Ready now | Ready now |

Deletion of the decisive row makes the two partial records identical. A reader given only that record cannot always recover the lost answer. A sender that also hides the loss and assumes Yes can produce the **exact same public receipt** as a genuine lift. Every subsequent faithful handoff preserves that error. A receipt-only checker cannot tell the two apart.

An honest receiver considers every way to complete the missing choices. It reports Ready exactly when all completions agree to release. It reports Hold exactly when every completion contains a No. It reports Unknown exactly when the evidence supports both outcomes. Hold and Unknown both stop this release. Only the former establishes that a refusal exists. An intact No alongside another missing row still yields Hold with loss reported.

This also separates a person's right to reconsider from our ability to reconstruct history. A later voluntary Yes can settle the present. It cannot tell us what disappeared earlier.

## What the proof assumes

The current roster is known independently, authentication identifies the actual actor, and the receiver has a trusted expectation of the correct scope and revision. The private channel and gate implement the modeled transition. The handoff channel either delivers the modeled message faithfully or reports its absence. The deliberately faulty translator is a counterexample outside that honest channel. There is no proof that an undetectably forged message will be caught. The downloaded JSON files are unsigned teaching examples.

The scope is an opaque identifier for the specific recording, purpose, version and audience. Changes to those terms need a different scope. The model starts from a complete private roster. It does not infer consent from silence or model the social conditions needed for informed, voluntary consent. It has no protective exception or final execution step.

## Nearby work

The [previous continuation study](../resume/README.md) supplied the collision question. The same public hold followed by precisely the same authenticated Yes can have two correct outcomes. The old answer alone is insufficient for the next step.

Chris's *PEA Core v1.1.3*, section 4, informs the example, particularly AE1, AE2, AE5, AE7, AE9 and AE11. This is a small application of those ideas. [Compare multiple refusals](../chorus/README.md). It is independent of operational PEA conformance.

## Unresolved

What is the smallest useful public response when even the timing of the final decision can expose the dissenter? Can a real deployment provide a private correction route and reliable freshness without turning the gate into a place that collects unnecessary personal history? Those are different questions from the logical results proved here.
