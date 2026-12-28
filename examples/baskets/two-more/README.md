# Two more reviewers

[Open the exercise](index.html) · [One-page example](example.pdf) · [How the bounds work](ARGUMENT.md) · [Proof and replay map](MAP.md)

A supplier says two new reviewers flagged six of the same cases. The buyer sees only two anonymous reports, before and after adding the reviewers. The totals can sometimes rule out a claim. They can also show precisely how much room remains for a different answer.

## Check the claim of six

The two reports cover the same 23 cases. Previous flags stay fixed. Each new reviewer can add one flag per case. The columns count cases by their total flags.

| Flags on a case | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Before | 7 | 2 | 6 | 2 | 6 | — | — |
| After | 1 | 4 | 6 | 3 | 4 | 4 | 1 |

**Exactly 4 through 8 double flags are possible.** Six fits. The reports can neither force six nor identify the cases.

The smallest explanation starts with two double flags in the old zero group, one in the two group and one in the four group. It leaves 4, 2, 3, 2, 4 single flags in the five groups.

To turn two singles into a double and a stay without changing either report, use two neighboring groups. Every such pair touches group 1 or group 3. Those groups have only two singles apiece. At most four trades fit. Make two trades between groups 0 and 1 and another two between groups 2 and 3. That reaches eight.

Try **Maximum**, then **One too many**. Use **Try a gap** to see how someone could offer the correct price of four for a selection that fails to justify it.

## The shared middle

Choose **Try the shared middle**. Three neighboring groups have 2, 1 and 2 singles. Either neighboring pair can make a trade. They need the very same middle single. Adding their separate maxima gives two, but at most one trade is possible.

Choose **Use the left pair**, then **Use the right pair**. The same two reports, and even the same total of one double flag, fit two different ledgers. The theorem about uniqueness asks whether the reports force a single total before anyone supplies it.

The exercise distinguishes these outcomes.

- **Impossible reports.** The row totals or a particular cumulative count cannot fit the premises.
- **Impossible overlap.** The two reports fit, but the proposed number falls outside their exact range.
- **Possible overlap.** A count ledger witnesses the proposed number. Other numbers may fit too.
- **Forced overlap.** The range has one value. Every group’s counts of neither, one and both are then fixed. Which reviewer supplied a single flag can still be unknown.

Use exact integer counts in common units. If cases changed, earlier reviewers revised their answers or counts were rounded, recheck the premises before interpreting any verdict. Nothing here establishes actual conduct, identity or independence.

## Carry the evidence

The page is local. Use **Enter my own reports** and **Save input** to write the two count rows and the target. The page never sends them anywhere. Use synthetic counts to practice. An empty group still gets a zero. The proof path accepts one to nine old groups and two more new groups, up to 256 cases per row and a target between 0 and 256.

| Counts | Result | Saved evidence |
| --- | --- | --- |
| [desk.csv](desk.csv) | Six is possible | [Review](examples/desk/review.json) · [Lean](examples/desk/Tables.lean) · [Rocq](examples/desk/Tables.v) |
| [shared.csv](shared.csv) | Two is impossible | [Review](examples/shared/review.json) · [Lean](examples/shared/Tables.lean) · [Rocq](examples/shared/Tables.v) |
| [short.csv](short.csv) | The new report is short by one through bin 2 | [Review](examples/short/review.json) · [Lean](examples/short/Tables.lean) · [Rocq](examples/short/Tables.v) |

With the [listed tools](MAP.md#replay) run

~~~sh
python3 -B certify.py desk.csv --compare examples/desk
python3 -B certify.py shared.csv --compare examples/shared
python3 -B certify.py short.csv --compare examples/short
python3 -B certify.py review.csv --save my-review
~~~

The last command expects your own file and a fresh directory. A reviewer can use their own original file with `--compare my-review`. The tool rebuilds the statements and checks them in both languages. It never executes submitted proof texts. The input bytes, including line endings, matter. The saved target selects a standard witness, which may differ from the one you chose by hand.

## Unresolved

How many different count ledgers can the same reports conceal, and how much does knowing the exact number of double flags narrow the field?
