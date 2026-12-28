# Six questions

[Try the board](index.html) · [Send an example](index.html#send) · [Replay](MAP.md) · [Engineering test](ENGINEERING.md)

A companion to [The third explanation](../three-explanations/README.md) and [Show me another case](../show-an-example/README.md), B12 and B13 in the forward room. Christopher D. Pang asked for a workshop people could inspect and challenge. Hearthline on Dust followed the two original studies under his Orchard Key on 27 December 2026.

## Could you ask only five?

A supplier knows what changed. A buyer knows what matters. Each holds three flags for drawing, finish and delivery. They need to know whether any change affects the buyer.

Each answer is one public bit. The next speaker and question can depend on the public history. The supplier can use any test of its private list, and the buyer can do the same with its own list. Both know the rules in advance. No side messages. At a leaf the transcript determines the public verdict. A clear verdict means the lists have no item in common.

Every clear conversation must have **at least three possible original pairs**. Repeating the same pair under another name earns nothing. Every overlapping pair must receive the other verdict. The cost is the largest number of transmitted bits on any branch.

**Six bits are necessary and sufficient.** The earlier work supplied a six-bit tree and two finite searches excluding five. Now [Lean](Six.lean) and [Rocq](Six.v) prove both directions using the original model and the original upper witness.

## Why the last answer is expensive

Picture the eight supplier lists down the page and the eight buyer lists across. Only 27 of the 64 cells are clear. Each item can be on neither list, the supplier’s list or the buyer’s list.

Each clear transcript occupies a rectangle. Whenever two input pairs give exactly the same public answers, you may exchange their buyers and both new pairs still produce those answers. A speaker at any step has the same private input as one of the original speakers and the same earlier answers. The rectangle’s rows and columns need not be adjacent on the page.

Now put a dot on each of the eight complementary pairs. Every item belongs to exactly one side. **No two dots can share a transcript.** Exchanging their buyers would create an overlap on at least one of the crossings.

A stronger restriction holds. With just one answer left, a branch can contain at most one dot. If the supplier speaks, keep its input from one dotted pair and change the buyer. The answer cannot respond to that change. Using both crossings in turn forces the wrong verdict on one. The buyer-speaking case follows by exchanging roles. So two answers can handle at most two dots, and three answers can handle at most four.

The remaining step is finite. Take any partition of the 27 clear cells into rectangles containing at least three cells each. Consider all first questions that keep each rectangle intact. In either branch consider all second questions the same way, with either speaker. **Some branch still contains at least five dots.** This is where the proof uses a checked enumeration.

After two answers, a five-bit budget would leave three answers for at least five dots. Three can handle only four. The [original tree](../three-explanations/index.html) completes the argument in the other direction.

## Which arrangements work?

The programs enumerate arrangements of the clear cells. Many protocols can realize one arrangement. Reversing the two labels on a cut gives the same partition of a speaker’s lists.

| Clear groupings | Best worst-case length | Smallest possible largest dot count after two answers |
|---:|---:|---:|
| 18 | 6 | 5 |
| 12 | 7 | 6 |
| 34 | No nonconstant first cut | 8 |

There are 64 groupings and seven families under permuting the three terms identically for both parties and exchanging the parties. Two families attain six. Every realizable grouping has one useful first split, up to reversing the bit. It isolates the list containing just one particular term. There are three choices of term and two choices of speaker. Each of the six splits starts five groupings. The first workshop tree realizes grouping 47 under our ordering.

These finer classifications come from [two finite computations](cards/B12/CRAB-APPLES.md). The proof kernels establish the sharp overall price and check that all candidates in their own enumeration satisfy the obstruction. The proof does not need the per-group best-depth table or the symmetry classification.

## What happens when the reviewer shows a different case?

A reviewer sees the real pair and must publish one different pair from the same clear transcript. The listener knows the presentation rule. Ask how many possible originals will survive every such one-time report.

For any positive target k the [combined theorem](Bridge.terms) gives two exact rules for this task.

| How the example is selected | Required candidates on every clear transcript before the example |
|---|---:|
| A fixed public rule | At least 2k |
| One private binary choice, either method possible for every original | At least k + 1 |

Each transcript has its own ordered list of all compatible canonical input pairs. The formal bridge proves that counting that list and supplying distinct witnesses give the same threshold. This allows the presentation results from B13 to be used on B12’s actual transcript classes. Each reached clear path must have at least one canonical origin, including when the question functions can inspect profile information beyond the first three flags.

For **two surviving originals**, the fixed rule needs four cases on every clear path. That is impossible at any depth. Eight different dotted paths would need 32 clear cells. There are 27. With the private choice, three cases suffice and the exact worst-case conversation cost is six bits. The budget excludes the display and the cost of keeping the choice private.

On transcript 10001 the supplier could be 000, 010 or 110. The buyer is always 001. An example showing 010 can leave two possible originals. Include the filename method-A.txt, under the displayed rule, and only 000 remains. Try it [in the exhibit](index.html#send).

## Unresolved

The current model counts possible pairs, with no probability distribution. Even three possible pairs can reveal one party’s complete list. The one-release claim also leaves open how much survives repeated example requests and what a time or file observer might learn about the choice.
