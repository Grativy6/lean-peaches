# B08 companion · One stamp early

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Study](../../index.html) · [Replay map](../../MAP.md)

## Do the two registers read the same message?

101 primary term lists. 2,251 headers, 968 conflict edges, 190 budget checks and 2,663 possible messages across two plans.

| Reader | Method |
| --- | --- |
| Python | Group by name, build conflicts from all owner pairs, then filter by the supplied mark. |
| Rust | Compare each pair of module vocabularies. Insert each message into two ordered dictionaries separately. |

**Shared ground** · The B101 list, literal headers ending in Law, basket order and the two proposed plans.

**Match** · 6,072 rows · two dictionaries. Two Rust builds · changed stamp and dropped edge detected.

[Outputs](../../results/joined.txt) · [Python](../../inspect_register.py) · [Rust](../../inspect.rs) · [Proof map](../../MAP.md)

The match is between the programs computing the table. Within that table, the two naming plans disagree about 59 shared messages. They classify 1,780 alike. Each recognizes 412 others that the other plan cannot read.

The digest covers P (prefix), H (header), E (edge) and X (cross-reading) rows, including LF. Test a duplicate stamp on B08 and hide the edge between B06 and B50. The two tests check different failure modes. Both programs could still be handed the same wrong set of files. Use the crosswalk for provenance.

**Limit** · Both programs see the same source files. A shared label alone gives no evidence that two claims mean the same thing.

`python3 -B inspect_register.py   ·   results/joined.txt`

SHA-256 `3574aae5bc32df77f1622292cb4315c4c650b96db65288fe6b48882c01721d43`
