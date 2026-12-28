# What makes that one bit worth buying?

[Back to the reader](index.html) · [First proof](ARGUMENT.md) · [Finite experiment](landmark.py) · [Results](results/Landmark.txt)

This is a next question and a hand argument. The current paired proofs include the 53-drawer collision, the general bit rule and the concrete decisions. The family and first-occurrence claims below are separate.

## A square and a triangle

Suppose a trustworthy clerk supplies the two highest distinct values H and J. Set J=0 if there is just one value. With D=H−J, when could the missing bit change M?

- A single height forces M=H/2.
- An odd largest factor 2c−1 ≥ 3 produces H/D=c² and M=D.
- An even largest factor 2d ≥ 4 produces H/D=d(d+1)/2 and M=D/2. Here D must be even.

Each feasible case can be realized by that largest factor and two extra factors two in B. Use at most one even chain to realize the scale. Thus for attainable pairs, two different scales are possible exactly when D is even and H/D is both a square and a triangular number greater than one.

Copper and Olive have H=72 and J=70. River and Hill have H=288 and J=280. In both examples the ratio is **36**, the square of 6 and the eighth triangular number.

## Matching the metadata too

For the pair of integers c=6 and d=8, the following templates give the two 51-drawer branches. They also suggest a family for larger square-triangular coincidences.

| Component | River | Hill |
| --- | --- | --- |
| Scale | 8 | 4 |
| Even-chain factors | 2, 2, 2 | 4 |
| Odd-chain factors | 2, 2c−1, 2c−1 | 2c−d, 2c−d, 2d |
| Example lengths | 2, 2, 2, 3, 21, 21 | 6, 7, 7, 31 |

For c²=d(d+1)/2 and c≥6, the inequalities c≤d<3c/2 give 2≤2c−d<2d. The number of slips is 4c on both sides. Their odd chains account for 8c−3 drawers. Their even chains each add six, making 8c+3 in all. The highest value occurs twice, with the runner-up occurring four times at River and twice at Hill. The largest compatible totals differ by eight drawers.

From (c,d)=(1,1) try the recurrence

    c′ = 3c + 2d + 1
    d′ = 4c + 3d + 1.

The first four ratios above one are 36, 1225, 41616 and 1413721. Expanding the products shows the equation is preserved, and the two indices strictly increase. The pilot checks seven steps. This construction only needs a growing family. It does not need a classification of all solutions.

## What the census checked

Enumerate sorted eligible length multisets in order of total drawer count. Compute B using the legal-word recurrence, then group by what the supplier can see. Ask for any two different numbers of minimum cards in a group.

| Visible information | First collision in the scan |
| --- | --- |
| H and J only | Two offices of sizes 29 and 37 |
| Drawer count, H and J | Both have 37 drawers |
| Drawer count, number of slips, H, J and copies of H | Both have 51 drawers |

The scan covered 68,904 offices through 49 drawers and 97,283 through 51. In the last row the program first encountered 3, 6, 11, 31 as the second office. Hill uses a different equally small witness. The reader checks both 51-drawer decisions using the named River and Hill deliveries. These comparisons ask for the least common size under the specific information in a row.

## A lower-bound route for 51

If the two largest values and the number of copies of the maximum agree, the odd-largest-factor side must have at least two longest blocks. For the smallest possible ratio this means two chains of length at least 21. At least one other odd chain must exist. Thus this side already has at least 45 drawers on odd chains. Five odd chains would require at least 51 before any even contribution.

Below 51 total drawers this side must therefore have exactly three odd chains and fewer than six even drawers. Its scale D is even. The possible even chains are a single length two (D=2) or two length twos (D=4). The single length four gives D=3 and cannot occur in a tie. The other side must realize D/2 and thus has **two fewer** even drawers. Both sides have the same number L of slips. With b odd chains the odd drawers total 2L−b. The second side would need only one odd chain to compensate for the missing even drawers, contradicting the rules.

The hand argument suggests the finite boundary is the true one. Can both proof systems carry the full statement from the two heights to this minimum?
