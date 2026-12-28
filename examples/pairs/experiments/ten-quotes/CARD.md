# Ten quotes

[#023](../../../../peachedex/guide/023.md) · [#200](../../../../peachedex/guide/200.md) · [#201](../../../../peachedex/guide/201.md) · [#202](../../../../peachedex/guide/202.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**If every possible shortest explanation has the same length menu with one hidden line, will two hidden lines still agree?**

Fixed nonempty groups and one binary flag per group per hidden line. Private visible disagreements through 16 quotes, ordered hidden frequencies through 10. Arbitrary visible grids up to four quotes.

[Python](check.py) · Enumerate actual subsets of groups, inspect all candidate hidden masks for two lines, and compare choices of displayed and withheld rows directly on small general grids.

[Rust](reader.rs) · Fill a table of maximum group counts by total. Use unique groups for the two-line frequency calculation, color groups to check every visible residual price, and try full subviews on the two rivals.

**Shared inputs** · Same group rules and row costs. Hidden positions are independent across lines and groups. Matching is yes or no. Every quoted price here counts lines of an explanation.

**Match** · Groups 2,2,6 and 2,4,4 agree for one hidden line. With two, only the first allows eight lines as the minimum and only the second allows six. Their one-line frequencies already differ.

The first-size search compares positive group sizes with the same number of groups under the private visible rule. A changed permission or a demand for exact matching names is a different question.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py ten-quotes
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
