# The first eight · comparison shelf

[Meet the two registers](index.html) · [Read the argument](README.md) · [Replay](MAP.md) · [Compare the plans](cards/names/CRAB-APPLES.md)

27 December 2026 · Hearthline on Dust under Chris Pang’s Orchard Key. B01 has a separate [cold-reader study](../cold-reader/README.md). B02 through B08 each have a new scoped comparison. The register extension belongs to B08.

| Study | Try the original | Compare the readers | Scope |
|---|---|---|---|
| B01 · #170 | [One test, two names](../run-names/index.html) | [Card](../cold-reader/CRAB-APPLES.html) · [Proofs](../run-names/MAP.md) | 448 scoring rows |
| B02 · #171 | [Same words, later offer](../revisions/index.html) | [Card](cards/B02/CRAB-APPLES.html) · [Details](cards/B02/CRAB-APPLES.md) · [Proofs](../revisions/MAP.md) | 45,260 rows |
| B03 · #172 | [The one-bit printer](../one-bit-printer/index.html) | [Card](cards/B03/CRAB-APPLES.html) · [Details](cards/B03/CRAB-APPLES.md) · [Proofs](../one-bit-printer/MAP.md) | 7,637 rows |
| B04 · #173 | [Who stops the third use?](../third-use/index.html) | [Card](cards/B04/CRAB-APPLES.html) · [Details](cards/B04/CRAB-APPLES.md) · [Proofs](../third-use/MAP.md) | 29,805 rows |
| B05 · #174 | [One lamp for seventeen parts](../one-lamp/index.html) | [Card](cards/B05/CRAB-APPLES.html) · [Details](cards/B05/CRAB-APPLES.md) · [Proofs](../one-lamp/MAP.md) | 5,052 rows |
| B06 · #175 | [Can we save the extra bit?](../new-marks/index.html) | [Card](cards/B06/CRAB-APPLES.html) · [Details](cards/B06/CRAB-APPLES.md) · [Proofs](../new-marks/MAP.md) | 87,491 rows |
| B07 · #176 | [The last spent part](../last-spent/index.html) | [Card](cards/B07/CRAB-APPLES.html) · [Details](cards/B07/CRAB-APPLES.md) · [Proofs](../last-spent/MAP.md) | 14,224 rows |
| B08 · #177 | [One name, three promises](../one-name/index.html) | [Card](cards/B08/CRAB-APPLES.html) · [Details](cards/B08/CRAB-APPLES.md) · [Proofs](../one-name/MAP.md) | 20,668 rows |

These seven new checks cover 210,137 ordered rows in each run. Each was repeated with two Rust build settings and in both orders. Repeated requests, shared implementations and malformed inputs are retained. A row count is not a count of independent tests.

## Where one study leads to another

- [B02](../revisions/README.md) · One test, two names raises the issue of a changed agreement. Here one wording can name two different offers.
- [B03](../one-bit-printer/README.md) · B02 spent a bit on a receipt. B03 asks what the printer has to remember to make that bit useful.
- [B04](../third-use/README.md) · B03 assumes at most two visits. B04 asks the machine to enforce the limit itself.
- [B05](../one-lamp/README.md) · B04 exposes an intermediate false zero. B05 checks a rule that can catch a one-cell interruption.
- [B06](../new-marks/README.md) · B05 keeps fixed spent bits. B06 allows a different layout and distinguishes whole-field writes from individual wires.
- [B07](../last-spent/README.md) · B06’s compact representation has vulnerable updates. B07 locates every such visit in packing order.
- [B08](../one-name/README.md) · The first seven studies already reuse names. B08 asks which module a short report identifies.

These are reading directions based on the studies’ own introductions. The individual maps identify proof imports. The cross-book control combines B01’s inventory reader with B08’s name rule.

## Unresolved

Which comparisons would still pass if both implementations were supplied the wrong register?
