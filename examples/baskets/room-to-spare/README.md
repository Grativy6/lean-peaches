# Room to spare

[Try the shrinking squares](index.html) · [Print one page](example.pdf) · [Read the argument](ARGUMENT.md) · [Replay](MAP.md)

**The maximum common clearance is 497/2792 of a square’s side, about 17.80086%.** We can move all four edges of every square inward by that much and keep seven hits on one connected bend. The same seven that gave the gentlest turn still work.

The experiment uses the same 62 simulated sunflower vacancies at 70% overlap and 32° rotation. One grid unit is one thousandth of a disk radius. A vacancy is represented by a closed unit square around its recorded position.

## What counts as clearance?

Choose one contact on the seam in each of seven distinct squares. Measure its shortest distance to any edge of its original square. The smallest of those seven distances is the common clearance. The seam may cross the outer boundaries on the way to its contacts.

| Targets | Largest clearance | Remaining side | Turn of a verified fit |
| --- | ---: | ---: | ---: |
| Any seven, including the seven from The gentlest turn | 497/2792 | 899/1396 | 118.980760° |
| Original seven from One bend | 3/431 | 425/431 | 153.239774° |

The example at maximum clearance turns about 0.10648° more than the least possible turn with zero clearance. It is a sufficient turn. We have not optimized angle and clearance simultaneously.

## The experiment

1. Choose **Just touch**. The first arm of the old optimum touches two outer corners. Watch row 11.
2. Choose **Maximum**. Now the contact is well inside the original square. It touches a corner of the smaller, permitted square. Inspect rows 22 and 57 too.
3. Choose **Just over**. Those three cells fail. The proof excludes every other possible placement as well.
4. Switch to **Earlier seven**. Changing the second trio cuts the best margin by a factor of about 25.57. The slider is relative to each group’s own limit.

For a requirement of **at least** the stated margin, equality is attainable. For a requirement of **strictly more**, the cutoff is the same and equality fails. In particular, demanding strictly positive clearance is possible. The new corners lie strictly inside the original squares.

## Unresolved

[What is the least turn at each clearance?](NEXT.md)
