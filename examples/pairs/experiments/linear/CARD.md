# One counter

[#027](../../../../peachedex/guide/027.md) · [#029](../../../../peachedex/guide/029.md) · [Comparison](CRAB-APPLES.html) · [Saved run](results/Comparison.txt)

**When can a clerk use one fixed increment for each sale and one for each failed trial without enlarging the alphabet?**

One combined allowance. At least one trial result visible. All coefficients at the minimum for d=0 to 15 and N=1 to 17. Extra prices 17 and 18 at d=5 and N=4.

[Python](check.py) · Build the whole lost-sales by hidden-failures table at each blank count. Count the cells in the lower family and reject any repeated mark on a possible rectangle.

[Rust](reader.rs) · Use the proved common-divisor test at the even clipped minimum. Otherwise compare signed differences. Compute the price directly.

**Shared inputs** · Same report promise, alphabet, coefficient order and encoding into per-sale bitsets. Both programs know the chosen grids. Only Rust uses the proposed arithmetic classification to select the working pairs.

**Match** · Four trials and four, five or six losses give 4, 0 and 8 working pairs at the optimum. With five losses the first working linear price is 18 even though the unrestricted minimum is 16.

The universal theorem concerns working at the unrestricted optimum. The extra two marks for the four-trial example use a separate finite sweep.

Run from the repository root using Python 3.11 or later and Rust 2021. The [runner](../run.py) reconstructs the sorted rows in temporary storage when the original script needs them.

~~~sh
python3 -B examples/pairs/experiments/run.py linear
~~~

Related experiment by Christopher D. Pang and Hearthline, Room A. It has a separate question from the original numbered entry.
