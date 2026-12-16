# Who already knows the periods?

[The three names](README.md) · [Overlap and calculation](PROOF.md) · [Try the reader](index.html)

Room A · 15 December 2026. Count possible **complete collections of updated records** at one fixed observation. The receiver knows the names, the initial arithmetic record and which withdrawal is requested. The same message must serve every single withdrawal. Natural input values have no upper bound.

## Given every named period

Let $b$ and $g$ be the original base and period. For at least three names let $H$ be the least common multiple of all periods $g_i$ after single withdrawals. Suppose $H>0$. Then $g>0$, $g$ divides $H$, and the exact number of extra labels is

$$D=H/g.$$

**Upper bound.** [The shared number](PROOF.md) is unique modulo $H$, and it already agrees with $b$ modulo $g$. Reduce it to the interval from 0 through $H-1$. It is $b+gk$ with $0\le k<D$. Send $k$. At removal $i$ reduce $b+gk$ modulo $g_i$ to get the active base. The requested modulus still has to divide $g_i$ for any remainder to be forced.

**Lower bound.** Start with any realization of those periods. Shift every entry by $0,g,2g,\ldots,(D-1)g$. All the known data stay fixed. If two shifts give identical updated records, every $g_i$ divides their difference. Then $H$ divides that difference, impossible between distinct shifts in the list.

[Price.lean](Price.lean) proves the reconstruction. [Shifts.lean](Shifts.lean) supplies the lower bound. [Alphabet.lean](Alphabet.lean) proves `price_iff` for arbitrary encoders into a fixed alphabet. These are arithmetic labels. The bit price is the least whole number of bits that can distinguish the labels.

### When zero is a period

- $g=0$ means all values are identical. The baseline already supplies the exact surviving value.
- $g>0$ and $H=0$ means at least one removal leaves one exact value. No finite alphabet suffices without a bound on values. For example, $k,k,k+1$ has period 1 and the same named periods $1,1,0$ for every $k$. Remove the last name and the answer is exactly $k$.
- With just two unequal names, no one number can represent the two different exact survivors. The price theorem assumes at least three names. With one name, its removal leaves an empty list.

## When the named periods must travel too

Here the receiver has $b,g,H$ and the ordered names. Assume $g,H>0$ and $n\ge3$. **This extension is a written construction with a finite checker.** The Lean price theorem above takes the named periods as given.

Every ratio $d_i=g_i/g$ is a positive integer. The ratios are pairwise coprime and their product is $D$. Each full prime power in $D$ must therefore be assigned to exactly one of the $n$ names. If $D$ has $w$ distinct prime factors, there are at most $n^w$ assignments. A name with no assigned power has ratio 1.

**For four or more names, every assignment occurs.** Thus the exact count in this information model is $D n^w$. The factor $D$ comes from the independent choice of shared base after the named periods have been fixed. Distinct period tables really are different records by the published [all-moduli comparison](https://github.com/Grativy6/lean-peaches/blob/cb08fefaf062a10759ee1b7e7bbab92175e730f8/CleanPeaches/Translation/Residue.lean#L127-L133).

### Construct the assignment

First work at baseline 0 and period 1. We want the period after deleting $i$ to be $d_i$.

1. For every prime power $p^e$ assigned to $i$, prescribe residues modulo $p^{e+1}$. Give $i$ residue 1, one other name $p^e$, and everyone else zero. These constraints combine across primes by the Chinese remainder theorem. Deleting $i$ makes all surviving differences divisible by exactly the required common power. Deleting any other name retains 1 and at least one zero at that prime.
2. We also need to prevent primes outside $D$ from creating extra factors. Choose distinct lifts for the first two names. For every outside prime dividing their difference, give the third a residue one greater than the first at that prime. All constraints are compatible. Choose distinct values satisfying the prescriptions for the first $n-1$ names. No outside prime puts those first $n-1$ together.
3. For each name $j$ among the first $n-1$, look at the other $n-2$ earlier names. They are distinct and number at least two. There are only finitely many outside primes that put them together. No such prime can occur for two different omissions. The two subsets overlap and their union is the first $n-1$ names. A shared prime would contradict step 2.
4. For each of these last primes give the final name a residue one greater than the common residue it must avoid. These constraints agree with the first step. The result has no outside prime common to any $n-1$ remaining values. Its named periods are exactly the prescribed $d_i$, and their pairwise greatest common divisor is 1.

Scale the values by $g$, add $b$, and use the translations already proved to select any label. [allocate.py](allocate.py) implements this construction. Its witnesses can be large. A cap on the input values requires a new count.

### Three names have a geometric constraint

The three periods are pairwise distances. The largest ratio must equal the sum of the other two. Conversely this realizes every allowed assignment. If $d_k=d_i+d_j$, put the values at $i,k,j$ equal to $0,d_j,d_k$ in that order. Their baseline period is 1 by coprimality.

At $D=30$ the two unordered possibilities are $2,3,5$ and $1,5,6$. Each has six orderings. The 12 period tables therefore give 360 full profiles.

## Small checks

The original period is 1 in this table. The receiver always knows the joint period $H=D$.

| Names | D | Named periods known | Only combined period known |
| ---: | ---: | ---: | ---: |
| 3 | 30 | 30 labels · 5 bits | 360 labels · 9 bits |
| 4 | 30 | 30 labels · 5 bits | 1,920 labels · 11 bits |
| 5 | 2 | 2 labels · 1 bit | 10 labels · 4 bits |

These prices were checked by generating the possible profiles and asking the CLEAN Rust reader for the smallest additional alphabet. They exclude the cost of the stated shared inputs. Run `python3 -B allocate.py 3 30` for the three-name count. In [boards.py](boards.py) select `three`, `four` or `five` and repeat with `--table`.

```sh
python3 -B boards.py --case three > "$OUT/profiles.json"
"$READER" --receipt "$OUT/profiles.json" profile
python3 -B boards.py --case copies > "$OUT/copies.json"
"$READER" --receipt "$OUT/copies.json" after-both
```

Use a fresh scratch folder for `OUT` and the installed Rust reader for `READER`. The second example prices the extra information needed to withdraw the two named copies together. [Read the assumptions](README.md#one-name-or-one-origin).

On 19,551 lists of length 3 through 5 with entries from 0 through 6, the calculated decoder agreed with direct computations and the [published CLEAN reader](https://github.com/Grativy6/clean-peaches/blob/c3cffce9176ac8a3f4af40c259ed3020cdf3595f/residues.py) after all 94,668 single-name withdrawals. A separate check of 33,772 constructed rosters used lengths 3 through 8, ratios 1 through 40 plus 60, 72, 120 and 210, testing two choices of baseline and label per feasible assignment.
