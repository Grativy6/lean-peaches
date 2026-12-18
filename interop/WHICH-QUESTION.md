# One answer, two signed questions

[Handoff chapter](../examples/handoff/README.md) · [Interactive exercise](https://github.com/Grativy6/clean-peaches#which-question-was-asked) · [Book fixtures](https://github.com/Grativy6/book-of-peaches/tree/main/vectors/which-question) · [Comparison](which_question.py)

The same eight numbers can arrive with two different meanings. Both examples use squared distances and the same 17-mark report. The last number is 765. Even having the full geometry cannot distinguish the two questions from that number alone.

Use Python 3.11+ with the Book's checker dependencies. Use trusted local checkouts of all three projects. The script imports their code. From Lean PEACHES run

```sh
python3 -B interop/which_question.py --clean ../clean-peaches --book ../book-of-peaches
```

The comparison uses [CLEAN #23](https://github.com/Grativy6/clean-peaches/pull/23) and [Book #6](https://github.com/Grativy6/book-of-peaches/pull/6). It checks the two signatures and the digest of their common subject, extracts the signed allocations and recovers both squared distances. It checks all twelve example handoffs against CLEAN, including the unresolved decision at cutoff 23 and agreement at 24.

The Book's working-terms reader reports one key on the same subject. The two declarations differ in the comparison fields. Keep those fields when carrying the record. The example makes no claim that the signer measured the right thing or had permission to act. Both permissions maps are empty.

This comparison runs without Lean. For a fresh kernel replay follow the [separate math instructions](../examples/handoff/MAP.md).
