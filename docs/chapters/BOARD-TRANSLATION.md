# A translation can fail even when both labels still fit

On a declared board, a translation predicts an answer about the **same underlying case**. Two codebooks can stay unchanged after a new case breaks that prediction.

Use `--translate-on-board BOARD PACKET VOCABULARY` to check the forward rule against every listed case on one board. An answer comes with the board’s byte digest, row count, original packet and vocabulary. A missing answer, bad label, wrong codebook or contradicted translation stops the operation. A reported row number starts at one.

The ordinary `--translate-receipt FROM TO PACKET VOCABULARY` operation still applies a supplied map across independently selected boards. It makes no claim that two sets of cases line up.

## Two reports and a ledger

[Two readings](../../examples/two-readings/README.md#the-row-that-breaks-the-translation) gives the reader two “yes” reports about 17. The first two cases suggest an agreement proves a second matching check. A copy breaks the prediction without changing either codebook. A missing source requires a third answer. [Try the repaired vocabulary](../../examples/two-readings/route-to-second.json).

## A three-row example

Start with 236,201 under ordinary Collatz steps. Let a smaller start take as many steps as it needs. Only the deadline on the original clock is fixed. [Board](../../examples/receipts/three-clocks.json) · [Executable example](../../reader/tests/receipt_exchange.rs)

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

The [input](../../examples/receipts/unit-first.json) encodes step 3. The [map](../../examples/receipts/first-to-three.json) gives `destination_answer` equal to `yes`, and `return_at_this_reading` equal to `ambiguous`. Both 0 and 3 arrive in time. Knowing only that someone arrived by step 3 loses that distinction.

The test constructs both boards, checks the two codebook hashes, demonstrates the stale prediction, requires the rejection and checks the repair on each row. The Collatz Marks source of these values is [`CollatzMarks.RunPair.three_clocks`](https://github.com/Grativy6/lean-collatz/blob/e1ff1096243fedd957bd35b9bce845cf892d1ac6/CollatzMarks/ThreeClocks.lean#L124). Rust checks the relation in the supplied table. Mathematical replay, completeness outside this table and permission to act have separate evidence.

## Can the receiver keep all earlier positives?

Imagine sending just the reading 236201 from the table above. Someone who knew the original row could have said “yes by step 0.” Can a receiver with only 236201 preserve every such yes, while saying yes only when the target holds?

```sh
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --retain-on-board examples/receipts/three-clocks.json by-0 yes by-3 yes
cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --retain-on-board examples/receipts/three-clocks.json by-0 yes by-42 yes
```

At step 3, rows 1 and 2 conflict. Row 1 passed the earlier test. Row 2 has the same reading but misses the selected target. At step 42 every row says yes, so a receiver can keep that earlier positive with the reading alone. Asking which row succeeded originally is a different question.

Here is the entire comparison. For each distinct reading, mark whether **any** earlier row has the selected label, and whether **every** row has the target label.

| Earlier positive exists | Target holds throughout | What a replacement can do |
|---|---|---|
| Yes | Yes | It must keep a positive here. |
| Yes | No | There is no sound replacement that keeps every earlier positive. |
| No | Yes | A positive is optional. |
| No | No | The receiver cannot claim the target here. |

The two labels are exact strings supplied by the caller. A label such as `open` can mean there was no verdict. This comparison does not decide the truth of an underlying claim. A missing or null answer stops the check. An earlier label with zero matches gives the explicit status `no_earlier_match`. The empty set of earlier successes can always be kept.

The command accepts a board path or `-` for standard input, followed by the earlier question and its positive label, then the target question and its positive label. It groups the listed rows by reading. A conflict names one-based row numbers. The rows can coincide if the original positive itself lacks the selected target label.

Append `--record` for a portable lookup under the key `board.retention`. The comparison includes the exact board digest, labels, match counts and the requirements per reading. The input rows stay on the sender's machine, but the grouped readings and labels are included in the output. Append `--chapter` instead to export the generated index. Saving that UTF-8 output as `retention.json` and using `--index retention.json --record board.retention` reproduces the direct record when the bytes match, including the final newline.

The [general Lean theorem](../../CleanPeaches/Translation/Replacement.lean) says exactly when some readable replacement exists. The [three-row application](../../checks/Replacement.lean) checks the contrast between the two deadlines. The [Rust implementation](../../reader/src/receipts/retention.rs) performs a finite check and makes no claim about unlisted states.

```sh
lake build CleanPeaches.Translation
lake env lean -DwarningAsError=true checks/Replacement.lean
cargo test --locked --manifest-path reader/Cargo.toml retention
```

Developed for Chris Pang’s three-room lab on 11 December 2026. Room A supplied the board check. Hearthline supplied the three-clock example and command-line test.
