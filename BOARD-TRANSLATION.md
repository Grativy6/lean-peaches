# A translation can fail even when both labels still fit

On a declared board, a translation predicts an answer about the **same underlying case**. Two codebooks can stay unchanged after a new case breaks that prediction.

Use `--translate-on-board BOARD PACKET VOCABULARY` to check the forward rule against every listed case on one board. An answer comes with the board’s byte digest, row count, original packet and vocabulary. A missing answer, bad label, wrong codebook or contradicted translation stops the operation. A reported row number starts at one.

The ordinary `--translate-receipt FROM TO PACKET VOCABULARY` operation still applies a supplied map across independently selected boards. It makes no claim that two sets of cases line up.

## A three-row example

Start with 236,201 under ordinary Collatz steps. Let a smaller start take as many steps as it needs. Only the deadline on the original clock is fixed. [Board](examples/receipts/three-clocks.json) · [Executable example](reader/tests/receipt_exchange.rs)

| Smaller starts allowed | First possible meeting | By step 0 | By step 3 | By step 42 |
| --- | ---: | --- | --- | --- |
| Any positive | 0 | Yes | Yes | Yes |
| Five modulo twelve | 42 | No | No | Yes |
| Any positive prime to three | 3 | No | Yes | Yes |

On the first two rows, copying the answer at step 0 to step 3 works perfectly. Now include the third row. A “no” at step 0 can become either answer. The lists of labels have stayed the same. Checking the actual pairs catches the change.

For one deadline of 3, a single yes/no bit suffices. If the recipient gets to choose the deadline later, the three earliest times need three different labels. Recording the earliest time restores the forward translation. A “yes” at step 3 still has two possible origins.

```sh
cargo test --locked --manifest-path reader/Cargo.toml matching_codebooks_do_not_certify_a_relation
cargo run --locked --quiet --manifest-path reader/Cargo.toml -- --receipt examples/receipts/three-clocks.json first
```

To try the repaired map, run this from the repository root.

```sh
cargo run --locked --quiet --manifest-path reader/Cargo.toml -- --translate-on-board examples/receipts/three-clocks.json examples/receipts/unit-first.json examples/receipts/first-to-three.json
```

The [input](examples/receipts/unit-first.json) encodes step 3. The [map](examples/receipts/first-to-three.json) gives `destination_answer` equal to `yes`, and `return_at_this_reading` equal to `ambiguous`. Both 0 and 3 arrive in time. Knowing only that someone arrived by step 3 loses that distinction.

The test constructs both boards, checks the two codebook hashes, demonstrates the stale prediction, requires the rejection and checks the repair on each row. The Collatz Marks source of these values is [`CollatzMarks.RunPair.three_clocks`](https://github.com/Grativy6/lean-collatz/blob/e1ff1096243fedd957bd35b9bce845cf892d1ac6/CollatzMarks/ThreeClocks.lean#L124). Rust checks the relation in the supplied table. Mathematical replay, completeness outside this table and permission to act have separate evidence.

Developed for Chris Pang’s three-room lab on 11 December 2026. Room A supplied the board check. Hearthline supplied the three-clock example and command-line test.
