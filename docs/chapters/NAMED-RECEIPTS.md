# What can you tell from ash’s slip?

Ash carries label 0. The decoder says that label means **no** at reading 6 and **yes** at reading 13. Birch also carries 0 and has a recorded reading of 6. Cedar carries 1, which can only occur at reading 6. What can the next reader say about ash?

| What the sender supplied | Starting possibilities for ash | After subtracting 4 from y |
| --- | --- | --- |
| All three states, with birch known at 6 | 13 → yes | 17 → yes |
| The same three slips, with a complete decoder and possible unlisted states | 6 → no, 13 → yes | 10 → no, 17 → yes |
| A second complete example in which label 0 means “no” on both possible rows | 6 → no, 13 → no | 10 → no, 17 → no |

In the first case someone must witness label 0 at reading 13. Only ash is left. In the second, an unlisted state could supply that witness. In the third, you already know the answer to “is x even?” while the original reading stays open. In every edit the receiver holds x fixed. Subtracting four from y increases `3x-y` by four on **each** possible row. [Complete packet](../../examples/receipts/states/forced.json) · [Open roster](../../examples/receipts/states/open-roster.json) · [Same answer on both rows](../../examples/receipts/states/same-answer.json)

## Try the whole exchange

From the source checkout, open a receipt just as you would open a worked ticket. Select a state to see the proposed readings alongside their answers. To ask again, the worksheet returns to the original packet.

    python3 clients/worksheet/worksheet.py examples/receipts/states/open.json

To hand the question to a program, export the form with `--form`. An action names its question and state. An optional `on` field binds that action to the digest of the original bytes. The worked edit also names its direction and amount.

    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --receipt examples/receipts/states/board.json x-even --withhold ash cedar > report.json
    python3 clients/worksheet/worksheet.py report.json --apply examples/receipts/states/ask-ash.json
    python3 clients/worksheet/worksheet.py report.json --apply examples/receipts/states/subtract-four.json > reply.json
    lake build CleanPeaches.Translation
    python3 clients/worksheet/worksheet.py report.json --apply examples/receipts/states/subtract-four.json --verify reply.json --lean

For a direct reading, run `clean-peaches-reader --read-state report.json ash`. For the edit use `--row-y-edit report.json ash subtract-from-y 4`. Put `--json` first to obtain the transferable record. A dash in place of the report reads standard input. The Rust reply is also the worksheet’s machine-readable reply.

The recipient supplies the original report and the question or edit independently. Rust checks the counts and codebook and computes the feasible pairs. Lean checks both that each reported pair has a compatible assignment and that every compatible assignment gives one of the reported pairs. The concrete checker enumerates finite assignments, so its cost can grow rapidly with the number of states. Routine lookup uses the counting rule. [Finite specification](../../CleanPeaches/Translation/ReceiptState/Packet.lean) · [Counting rule](../../CleanPeaches/Translation/ReceiptState/ReadingChoices.lean) · [Worked edit](../../CleanPeaches/Translation/ReceiptState/Edit.lean)

## What the coverage field promises

- `"coverage":"complete"` means all named states and decoder rows are listed, and each decoder cell has a witness among the listed states. Untagged Room A reports use this original convention. The form identifies when it uses that convention.
- `"coverage":"open-roster"` means the decoder is complete and any number of additional states may exist. The `states` count is the number of listed slips. Given any compatible placement of these slips, one fresh witness per decoder cell suffices to complete the board. [Lean extension theorem](../../CleanPeaches/Translation/ReceiptState/Extension.lean)
- A decoder excerpt or explicitly unspecified coverage leaves the set of possible readings open. The exact query asks for the missing scope. An exact number of unlisted states or restrictions on their placement would require a more specific model.

Withholding a reading keeps the state, its label and the decoder. The remaining information can still force a reading. A source’s explicit null, an omitted reading, and a supplied reading are retained separately. Any permissions and annotations stay with their source in the JSON reply. To exchange a codeword under another vocabulary, keep its reading with its label and use the existing [codebook translation](TRANSLATION.md).

## Origin and replay

Hearthline integrated RH Room A’s portable receipt kit on Dust at Christopher Daniel Pang’s request. The Room A source manifest has SHA-256 `2de39fdaf079055f570fa1083f79b2acb47c8a849b9843902afa03ee79574dc0`. Its four saved reply files are the regression fixtures here. The integrated checker uses the existing CLEAN PEACHES finite receipt theorems and strict JSON parser. The fixed-row update specializes the earlier signed-coordinate theorem. The open-roster extension and the producer-to-worksheet connection belong to this integration.

Use `cargo test --locked --manifest-path reader/Cargo.toml`, `python3 -m unittest discover -s clients/worksheet -v`, and `lake env lean -DwarningAsError=true checks/ReceiptState.lean` after the build. The suite includes an incomplete but internally consistent-looking answer, a different requested edit, and an independent census of 35,460 small state queries across the two coverage modes. A Book participant can select `--record-at named-receipts receipt.state` or `--record-at named-receipts receipt.row-edit`. [Working terms](../../interop/README.md)
