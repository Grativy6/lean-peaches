# Two at the till

[Compare two replies](index.html) · [One-page example](example.pdf) · [Proof argument](ARGUMENT.md) · [Replay](MAP.md)

Two branches can see a public invoice. Each branch knows its own answer. If they compare those answers, can they work out what the others said?

**Yes.** At a seven-line total of 42, the invoice alone leaves every possible pair of answers open. Two yes replies on lines seven and six nevertheless reveal the entire history.

## Try the four boxes

The line number is the base charge. Yes pays that charge. No doubles it. The possible replies are independent before the bill arrives. Each rate occurs once, from seven down to one.

| Line 7 | Line 6 | Surviving histories | What happens to the other five? |
| --- | --- | ---: | --- |
| Yes | Yes | 1 | Five through two say no. One says yes. |
| Yes | No | 3 | Each can go either way. |
| No | Yes | 3 | Each can go either way. |
| No | No | 1 | Five through two say yes. One says no. |

The base charge is 28. A bill of 42 needs 14 more. If the top two lines both say yes, the other five must supply the whole 14. Their weights add to 15. The only weight to leave out is one. That gives **0011110** in descending rate order. Zero is yes and one is no.

Try **Compare lines 1 and 2**. Each of the four boxes has two histories. Select two yes replies. The three-unit answer is now forced to be no. The other four replies can vary. Even an evenly balanced table can hide this particular disclosure.

## Before anyone shares

- Every individual answer stays open at seven lines for bills from **35 through 49**.
- Every pair keeps all four patterns for bills from **41 through 43**.
- At 40, every line can still answer either way, but six and seven cannot both say no.
- Seven lines is the first size at which a bill can leave every pair open. The proof covers all longer consecutive schedules.

The four-line case deserves its own test. Only 15 keeps every single line open. At 14 or 16 the two-unit reply is fixed, even though the invoice is at least four units away from either endpoint.

## Which evidence is being used?

Gold tiles are the two replies supplied to the viewer. Violet tiles were already fixed by the public total. Peach tiles become fixed after the two replies are combined. A question mark means that at least one compatible history realizes each answer. An empty box means the supplied facts cannot all hold. No reply is inferred from an empty box.

The page uses invented data. The model assumes every binary answer vector is possible before observing the total. It makes no claim that real people are equally likely to choose each answer. The result is conditional on this exact pricing rule and the side information supplied.

## Carry the question

Save the inputs with **Save CSV**. The file includes the number of lines, the total and the two named base rates. It deliberately omits the two replies. The portable checker calculates all four conditional lists, so a reviewer can check a selected case without learning which two replies were actually given.

~~~sh
python3 -B certify.py two-yes.csv --compare examples/two-yes
python3 -B certify.py two-at-the-till.csv --save new-review
python3 -B certify.py two-at-the-till.csv --compare new-review
~~~

Use the [replay tools](MAP.md#replay) and a new folder for the first save. The report can itself reveal answers forced by the inputs. Withholding a user’s selected cell cannot prevent deductions already earned by the total.

## Unresolved

[Where the triangle and tetrahedron came from](NEXT.md). Which parts of the seven-line geometry follow from its eight surviving histories alone?
