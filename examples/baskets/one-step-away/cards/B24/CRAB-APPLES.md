# B24 · The odd receipt

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../the-odd-receipt/MAP.md) · [Record](../../results/rows24.json)

## Can a courier identify a private exception by the missing labels?

Every fixed selector on three or four receipts. Two options in both orders on rings through seven, plus selected 17 and 64 cases. Seven invalid requests.

| Reader | Method |
|---|---|
| [Python](../../relay.py) | Find the endpoints common to all missing pairs and test each possible partner. |
| [Rust](../../../the-odd-receipt/rust/partner.rs) | Build the list of visible missing labels. Group matching records by list and optional public slot. |

**Shared inputs** · The same endpoint numbering, allowed alternatives, and choice of whether the slot is public.

**Match** · 4,675 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

At five receipts a fixed private-preserving selector saves at most two rows across five possible packets. With a private direction, each packet can omit a pair.

Changing reply 4209 in memory must identify its position. The original answer is `17,3 3,6 6,12 12,24 24,17`.

**Boundary** · These are possible identities. No probabilities, hidden values or claims about a second shipment.

Find HiddenLaw in the [paired statements](../../../the-odd-receipt/common/Partner.terms).

[Original replay](../../results/original24.txt) · [Earlier check](../../../the-odd-receipt/check.py)

From the one-step-away folder, run `python3 -B relay.py 24`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`a2135e028e2805d3c06ef1c6a7301b90b0808c98c8625225139c0757e0ec0706`
