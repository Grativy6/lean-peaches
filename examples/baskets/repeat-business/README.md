# Repeat business

Christopher D. Pang with Hearthline · PEAR workshop · 26 December 2026

[Try the linked shipments](index.html) · [Proof map](MAP.md) · [Paired statements](common/Dispatch.terms) · [Rust reader](rust/dispatch.rs)

## Human notes

Last month a courier saw the pair 1+2 missing from the list. This month it was 1+5. Both deliveries, considered separately, left two possible exceptions. **Once the courier knows the exception stayed fixed, only receipt 1 can explain both.** If the sender also promised to use the same private direction every month, no exception explains both.

The same observations can identify an input under one promise and contradict another promise. Check the claim that makes the two shipments comparable.

## Try it in a minute

Use **Alternate** with **All** deliveries visible. The second packet identifies receipt 1. Choose **Odd**. Receipts 1 and 2 both fit. The courier keeps seeing the very same pair. Now tell the reader that the office must alternate its turns. Both still fit. A hidden delivery advances the clock.

Select **All** again. Change the promise to **One private direction for the whole run**. The log now contradicts the promise. Change the example to **Repeat pair** to see two valid answers. Finally try **Always take the clockwise neighbor**. The first package now determines the exception. No extra value was opened.

## Model and exact test

The named receipts are arranged on a ring of size n ≥ 3. One fixed exceptional receipt affects how two offices divide credits. The exceptional index and a neighboring index form the only omitted pair on a shipment. The [previous study’s law](common/Partner.terms) supplies the single-packet result. Each choice is adequate for a recipient with the remaining values. Our courier sees only the labels on a specified subset of deliveries. Every observed packet is linked to the same policy. The private directions and grant values stay hidden.

A sender’s public rules specify which direction histories are possible at each index. They can restrict different indices differently. Assume first that a particular true history is admitted. When at least one packet is visible, another index explains the record **if and only if** both conditions hold.

1. The true sender turns the same way on every visible delivery.
2. The neighbor on that side has at least one admitted history taking the opposite turn on **all** those deliveries.

The first visible edge already pins the only possible rival. Each subsequent visible pair must contain both endpoints. On a ring each endpoint reaches the other in exactly one direction. The reverse history witnesses sufficiency. With no visible deliveries an alternative exists exactly when some other index has an admitted history.

Hidden turns can still matter to a sender’s rules. The test requires one permitted **whole history** at the other endpoint. Choosing a different explanation for each delivery does not suffice.

## How often does another explanation survive?

Fix the actual receipt. Allow both turns at every step and count complete direction strings of length t. Let r be the number of visible steps.

| Visible steps | All strings | Strings with another possible receipt |
| --- | ---: | ---: |
| None | 2ᵗ | 2ᵗ |
| At least one | 2ᵗ | 2 × 2^(t − r) |
| All, with t positive | 2ᵗ | 2 |
| 9 of 17 | 131,072 | 512 |
| 17 of 17 | 131,072 | 2 |

For a specified direction, every visible step is fixed and every unobserved step can go either way. This gives 2^(t − r) possibilities. When r is positive, the two choices on visible steps give disjoint families. When r is zero they coincide, which is why blindly doubling would be wrong. These are exact counts. The fraction 2^(1 − r) for r ≥ 1 becomes a probability only under a uniform choice of complete strings.

**What surprised us.** Under a held private direction, both allowed histories always retain a rival. With unrestricted new choices, only two of 131,072 possible 17-turn histories retain one after full observation. Increasing the sender’s options can create more ways to identify it. Keeping one private decision fixed can help in this particular model.

## What a reviewer can ask for

- Why should these shipments have the same exceptional index? If that has changed, combining the records assumes too much.
- Did anyone reveal the orientation, a value, or the selector’s initial phase? If so the courier may have more information.
- Which complete history witnesses the claimed alternative? Try to replay it under the same rule.
- If the reader returns no candidates, review the records and assumptions before drawing a conclusion about any person.

## Unresolved

What if a reviewer can test every pair of deliveries, but never sees all of them at once? Is a check that passes on every pair enough to trust a long run? The answer may depend on whether we tested one example or every allowed history.
