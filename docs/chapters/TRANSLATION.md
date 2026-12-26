# Three things you can carry

**A bundle is a size. A hook is an address. A bit is one choice between two possibilities.** A fact can take many proof steps and cost zero extra bits to pass to somebody who can already recover it from the reading.

## Take away one less piece

The signed rule is twice the red length minus the blue length. Red stays 7. Taking away 11 blue leaves 3. Taking away 10 leaves 4. You can predict the direction before calculating either total. Take away one less piece and one more stays on the bench.

Make the new 4 one bundle. Seven fills one bundle with three pieces left. Ten fills two with two pieces left. The readout is whole at this scale while both pieces leave a remainder. The forward direction works whenever both pieces are whole. For a nonzero reading, divide each piece by that reading to test the return for every passing rational scale. At a cancelling row, any nonzero piece can still be made half a unit while the readout stays zero. [Return proof and explicit probe](../../CleanPeaches/Translation/IntegerRow.lean)

    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --work row.bundles 2 7 -1 10

## Follow the tag

The tag at old hook 6 weighs five. Move every tag two hooks left and its weight is waiting at new hook 4. To recover a new hook’s reading from old measurements, run the address shift backward. If that old hook was never read, its value stays open. A measured zero has a different entry. Passing from matched slices to equal weighted totals also needs the outer measure to preserve the translation. [Address proof](../../CleanPeaches/Translation/Address.lean) · [Fibre caller](../../CleanPeaches/FibreIntegral.lean)

    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --work fibre.address old 6 -2 6=5
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --work fibre.address new 4 -2 4=0

## Hand a question to a chair

Ask for a short rule with `--brief KEY`, exchange the full entry with `--record-at handoff KEY`, or send a [consultation request](../../examples/requests/signed-row.json). The question can be an exact key or an unambiguous Lean declaration. The reply keeps the original request, entry and source digest alongside the worked result and its human reading. The caller can deliver that reading and retain the complete record. A specified empty array runs the empty row. A null input remains unspecified. [Request format](../../reader/consultation.schema.json)

    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --consult examples/requests/signed-row.json
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --json --work box.scale-reading 4 2 at-most 3
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --work ideal.allowance 3 2

The scale example gives **at most 24**. Four coordinates contribute three net powers of two because the content already carries one. A starting ceiling yields a ceiling at the destination. The ideal example allows 3 × (1/3)² = 1/3 for a covering box. The measured integral can be smaller. [Scaling](CONTENT-SCALE.md) · [Ideal charges](UNIT-BOX.md)

## Bring a chapter

Use `--index FILE_OR_DIRECTORY` to open local chapters alongside the shipped ones. Repeat it to consult several sources. A rule or open question can omit a Lean declaration. The record preserves the source index digest, unknown fields, exact numbers and explicit nulls. An explicitly chosen manifest selects the eligible indices before a shared name is resolved.

    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/chapters --find vocabulary
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/chapters --record field.vocabulary
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --index examples/chapters --record-with examples/field-notes.sources.sha256 field.vocabulary

## What does the answer cost?

Group a finite board’s states by their retained reading. Within each group, count the distinct answers to the requested question. The largest count is the necessary and sufficient receipt alphabet. Its base-two logarithm rounded up gives the least fixed width. The decoder operates on reachable reading/label pairs. The receiver knows the board, question and decoder. Delivery of the table and permission to use it have their own terms. This implements Christopher Daniel Pang’s Single-Cut Transport Lemma v1.0, Theorem 9. [General proof](../../CleanPeaches/Translation/Receipts.lean) · [Three prices on one row](../../CleanPeaches/Translation/RowOnNine.lean) · [Published paper](https://doi.org/10.5281/zenodo.24770855)

Two vocabularies can charge the same one-bit price and give the bit different meanings. At reading 0 in the examples, “right” is label 1 on the left board and “ahead” is label 0 on the right. At reading 3 each is the sole answer and both use 0. Flipping every bit would make an unreachable label. A parallel Hearthline QA room identified this dependence on the decoder. [Left board](../../examples/receipts/left.json) · [Right board](../../examples/receipts/right.json) · [Declared vocabulary](../../examples/receipts/vocabulary.json)

    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --receipt examples/receipts/left.json side
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --send-receipt examples/receipts/left.json side a > left-message.json
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --translate-receipt examples/receipts/left.json examples/receipts/right.json left-message.json examples/receipts/vocabulary.json > right-message.json
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --read-receipt examples/receipts/right.json right-message.json

Use UTF-8 output for these redirected JSON files. A message names its question, codebook digest, retained reading and label. Hidden states yielding the same reading and answer send identical packets. A board can additionally declare `subjects` by question. The sender’s subject stays on the packet, and decoding returns the receiving board’s subject when supplied. The digest identifies only the code assignment. It is SHA-256 of the compact UTF-8 JSON array `["clean-peaches.codebook/1", question, rows]`, with rows `[reading, sorted_distinct_answers]` and readings and answers ordered lexically by their UTF-8 bytes.

Translation keeps the source packet and declared vocabulary with their digests. At the selected reading, two known source answers mapped to the same destination make the return ambiguous. An omitted correspondence can leave it unresolved. The Lean theorem states the condition for recovering the original answer there. [Answer-map proofs](../../CleanPeaches/Translation/AnswerMap.lean)

The optional Book comparison uses independently signed terms on an exact theorem entry. The participants keep their own decisions, permissions and standing. The mathematical proof and the reader work with an empty stamp list. [Working terms](../../interop/README.md)
