# B09 · What did the yes reveal?

[Editable](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../private-lists/MAP.md)

## What else can a listener recover?

The 167,543 original inputs plus 131,072 seven-key cases. Both public transcripts and the joint bit. Includes eight invalid queries.

A direct and a switched trace both leave 32 input pairs in our worked example. One leaves a single possible supplier set and the other leaves sixteen. The answer bit by itself leaves 2,187 pairs.

| Reader | What it did |
|---|---|
| [Python](../../paths.py) | Predict each public path from flags and opening length. Group answers by their visible bits. |
| [Rust](../../../private-lists/rust/checklists.rs) | Simulate both parties and decide the final bit from local and transmitted flags. |

**Shared inputs** · Same synthetic queries and checklist order. The Rust file also appears unchanged in B10.

**Match** · 298,615 rows agree. Two builds · two orders · wrong path at the same verdict detected.

The original comparison includes the direct transcript, switched transcript and joint answer. The extra seven-term grid covers all 128 × 128 input pairs at all eight opening lengths. The same number of 17-term complementary cases covers a different population.

**Boundary** · A real observer may see timing or side signals. The extra seven-key grid is a finite check.

Run from the two-books directory with `python3 -B paths.py`. [Original comparison output](../../results/paths.txt).

SHA-256 `d73e59a5f685ea07774748cd6ebae1dbaf7b9182af09a97536af62370c40e0cf`
