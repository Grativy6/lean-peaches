# The receipt, the file and the run

[Inspector](index.html) · [Lean](lean/WhichReader.lean) · [Rocq](rocq/WhichReader.v) · [Evidence](MAP.md)

## What made this a real question?

A static review of Grativy6/lean-peaches at [eefab29b](https://github.com/Grativy6/lean-peaches/tree/eefab29be2251acede1e3f8a043d7a392daf2d2a) pointed to two historical source manifests embedded in the Rust reader. Finding F-01 raised a question about what those identifiers can establish. This experiment checks the reader at the reviewed commit and two earlier commits. It makes no change to the original repository or its historical manifests.

- [change.rs](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/reader/src/change.rs#L227-L229) hashes the embedded changes manifest for the implementation field.
- [receipt_state.rs](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/reader/src/receipt_state.rs#L358-L368) hashes the named-receipts manifest for the checker subject.

A digest of a historical file can correctly identify that file in the comparison while the current program remains ambiguous. The data below include the full command outputs. Equality of outputs and of built files was tested on the complete bytes. The retained hashes make comparison convenient. The reasoning never requires a theorem that a digest distinguishes all possible files.

## Six builds in the room

The experiment extracted the Rust sources, lockfile, Cargo manifest, embedded keystones and referenced checkpoint files from each named Git object. Each build ran the same input for a successful edit, an information request and an unknown-field control.

| Row | Revision | Profile | File in inspector | SHA-256 prefix | Error path |
| ---: | --- | --- | ---: | --- | --- |
| 0 | [40309199](https://github.com/Grativy6/lean-peaches/tree/403091992c3f47a6b900ce40b351d780f501244e) | dev | 1 | 57e4684507d1d436 | CHANGES.md |
| 1 | [40309199](https://github.com/Grativy6/lean-peaches/tree/403091992c3f47a6b900ce40b351d780f501244e) | release | 2 | 963e96393d195897 | CHANGES.md |
| 2 | [93698838](https://github.com/Grativy6/lean-peaches/tree/9369883864e62ae81e05813b779bf31b18eec9b0) | dev | 3 | 54a57f44065f8606 | docs/chapters/CHANGES.md |
| 3 | [93698838](https://github.com/Grativy6/lean-peaches/tree/9369883864e62ae81e05813b779bf31b18eec9b0) | release | 4 | 522e09d6809f2d6d | docs/chapters/CHANGES.md |
| 4 | [eefab29b](https://github.com/Grativy6/lean-peaches/tree/eefab29be2251acede1e3f8a043d7a392daf2d2a) | dev | 3 | 54a57f44065f8606 | docs/chapters/CHANGES.md |
| 5 | [eefab29b](https://github.com/Grativy6/lean-peaches/tree/eefab29be2251acede1e3f8a043d7a392daf2d2a) | release | 4 | 522e09d6809f2d6d | docs/chapters/CHANGES.md |

All six declare crate version 0.1.0. In the selected build inputs only reader/src/change.rs changed between the first two revisions. The diagnostic points at a moved guide. The final two commits have identical reader inputs. For each profile the main executable files for those two commits were byte-for-byte identical. This is a comparison of these builds on this host.

The edit request took the reading from 4 to 3. The state request described a three-state example. Neither success response broke any tie. The failed command split the first two rows from the last four. With the profile this split identifies a file in this sample. Connecting two runs requires separate evidence that the same executable was used.

## A single answer

Write H for the admitted histories. Let T(h) be the answer we care about, R(h) the receipt and W(h) an additional observation. A version could mean a source revision, a build configuration or a particular file. Choose T before deciding what evidence suffices.

For an observed record r form the set of distinct T(h) for which R(h) = r. The program in each language computes this list, dropping repeated answers. A claim a is justified exactly when this set contains a and every member equals a. **MembershipLaw** and **VerdictLaw** prove both directions. An empty set gives no positive conclusion. Two disagreeing histories give an explicit reason to leave the answer open.

In the six-build example the first file identifies its only source revision. The third file leaves two. A file beyond this catalog identifies none within it. **CertaintyLaw** checks these three cases. The display numbers the files 1–4, and the proofs index them 0–3.

## An answer on every possible input

A decoder of R and W for every admitted history exists exactly when

~~~text
R(i) = R(j)   and   W(i) = W(j)   imply   T(i) = T(j).
~~~

Necessity follows by giving identical data to the same decoder. Conversely, fill a finite table with the correct answer for each pair of observations. Repeated keys agree by the condition. Assign any default to unreachable keys. That last choice makes a total function possible but grants no authority to use its default as evidence. The single-answer rule above requires a reachable record.

The pinned **RunNames** study supplies this constructive equivalence. **EvidenceLaw** and **ReceiptLaw** specialize it. **ReplayLaw** shows why repeated processing of an uninformative observation cannot help.

## What does a witness need to send?

Here the witness can read both the receipt and its own observation. The receiver already has the receipt. Define M to be the largest count of distinct target answers behind a receipt, with value zero for no histories. Then an exact witness using at most k different labels exists if and only if

1. R and W together determine T.
2. M is at most k.

**Lower bound.** Fix r. Feed a proposed decoder r and each of the k labels. The list of answers it can return has length k. It must contain each distinct answer compatible with r. Repeating this for all r proves the bound. If the witness observes two indistinguishable histories needing different answers, its encoder must emit the same label there. No finite label budget fixes that.

**Construction.** Use R and W to determine T. Both parties compute the list belonging to r in the same order. The witness sends the index of T in this list. The receiver looks up the indexed value. The two formalizations prove this index fits and the lookup returns the original answer. The same labels can be reused behind other receipts.

**WidthLaw**, **SlotBudgetLaw**, **PriceLaw** and **UnlimitedLaw** prove these statements for arbitrary finite tables, including empty ones. With b bits put k = 2^b. **Sharp** checks sufficiency at the stated number of bits and failure with one fewer. The tag index has no power to establish the honesty of its issuer.

## Someone has to see the distinction

If the witness sees W alone, give each possible value of W a color. Whenever two histories share R and require different T, their W values must receive different colors. A color is just a label. **UninformedLaw** proves this requirement exactly characterizes which label budgets work for such a witness.

A small example has receipts admitting the pairs AB, BC and CA. A witness who sees the receipt needs one bit to mark the first or second member. One who sees the letter alone must keep every pair apart and therefore needs three labels, or two bits. **TriangleLaw** proves both costs. This is a mathematical control, separate from the observed reader data.

## Did anything run this time?

The six measured scenarios represent six successful edit runs with one selected build per scenario. Four additional hypothetical histories carry a previous result from one of the four main files without a new execution. The old file label travels with the result. There are now five distinct answers to the current-file question, including no fresh run.

**RunOrCopyLaw** proves a record passed forward with its old file label cannot distinguish those cases, regardless of the label budget. **PresenceLaw** computes the new prices. **LiveLaw** proves that, for this copy model, a trustworthy fresh-versus-copy observation plus the file label recovers the answer, while each alone fails. The copy history assumes explicit knowledge that the old result was reused. A missing observation never certifies that nothing ran. A dishonest producer claiming some other executable, a different build process or extra side channels would require additional histories.

## What the mathematics leaves outside

The recorded experiment reads the main executable file associated with the live Linux child, compares it to the staged build, then writes the exact input and obtains the result from the same child. The witness is this local launcher and its host. Its observation covers the main file at that point. It does not inspect every loaded library, later in-memory behavior, hardware or kernel. Retaining a JSON report cannot by itself prove that the report was faithfully recorded or that a later event occurred.

A source folder, a file, a build event, and an execution are different objects. The review can ask for a different one without invalidating the others.

## Unresolved

[Which evidence could a recipient independently check?](NEXT.md)
