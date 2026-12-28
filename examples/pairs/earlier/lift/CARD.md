# Crab Apples · Before the lift

[Prediction](index.html) · [Proof map](MAP.md) · [Written result](ARGUMENT.md) · [Save a challenge](CRAB-APPLES.html)

## Human notes

28 December 2026 · Room A, Hearthline on Dust for Chris Pang under the Orchard Key. This comparison keeps the public questions [#155, #156 and #157](origin/selections.json) distinct. The new questions concern choosing a label before learning a schedule and losing a reading with or without its timestamp.

### What was compared

[Python](check.py) visits actual positions and times. [Rust](reader.rs) uses arithmetic descriptions of the groups and a separate comparison of ordered records. Both implementations start at phase zero, use the same integer meter, the same schedules, the same loss allowance and the same row convention. They were written in one room. The older proofs and these programs share the observation law.

There are 41,155 [numeric rows](results/rows.txt). Positions are numbered from zero. The first five fields identify a case. All fields are decimal integers, sorted numerically as tuples with spaces and LF. Each group below lists the five key fields followed by its result fields.

* **0** · `0 N g 0 0 K b`. Snapshots on 0–32 positions and integer widths 1–32. Python measures the largest group. Rust uses min(N,g). K is the minimum alphabet, b the minimum fixed bit width. With no positions the required alphabet is empty and zero bits suffice.
* **1** · `1 N s i 0 p g sum base first`. Every floor for N=1…32, stride s from 0 through 2N. Python stops at the first return to the starting phase and sums in reverse order. Rust uses g=gcd(N,s), period p=N/g, base sum (p−1)(s/g−1)/2 for p>1 and zero for p=1. The raw sum is base+floor(i/g). First is the lowest floor in the block.
* **2** · `2 N s u 0 K bad`. Every pair 0≤s<u≤N for N=1…24. Python reconstructs every floor under either stride with one fixed residue label. Rust takes the larger block size K and counts whole blocks whose first floor is not divisible by K. Bad counts the (stride, floor) cases where adding the saved label directly to the block start gives a wrong answer.
* **3** · `3 N mask e 0 K`. Every subset of ticks 0…N−1 for N=1…11 and e=0,1,2 omissions. The low mask bit chooses tick zero. The observer knows the surviving schedule. Python removes actual ticks and groups by the surviving sums, checking equality with the whole-word groups. Rust sorts the cuts at N−t for nonzero timestamps and includes both endpoints 0,N. K is the largest span of up to e+1 consecutive gaps.
* **4** · `4 N s r e posted hidden`. Positive divisor strides s for N=1…16, r=1…3 sweeps, e=0…2 losses. The times are multiples of s from zero through rN−s. Python collects the largest tied groups with and without knowing which ticks survived. It verifies that a residue label of that size separates each hidden group, providing a matching upper bound. Rust predicts min(N,s(1+floor(e/r))) and min(N,s(1+e)) respectively. These expressions are tested on this finite grid. The separate formal proof treats the exact example N=12, s=4, r=2, e=1.
* **5** · `5 N mask 1 0 edges K residue`. All nonempty subsets of ticks 0…2N−1 through N=5, with one hidden omission. Bit iN+j in edges means floors i>j can share a whole surviving word. Python constructs the words and tries all labelings up to renaming. Rust compares two nondecreasing records using the size of their multiset intersection, then finds a smallest cover by sets of pairwise distinguishable floors. K is the minimum alphabet. Residue is the least alphabet for labels i mod K. They coincide on this grid.

Using the entire erasure allowance suffices when counting worst cases. If two words already agree after fewer deletions, erase further corresponding positions from both. In the posted case the extra deletions are the same ticks. If the budget exceeds the number of ticks, the empty record is allowed. Each counted label problem still assumes knowledge of the original schedule.

### Objections to keep

The direct-addition shortcut fails on 1,504 of the 2,600 two-stride menus. At ticks 1 and 5 with three positions and one missing timestamp, the surviving value could be 0, 1 or 2. Each fits two floors. Yet every pair has a common possible reading, so the passenger needs three labels.

[Transcript](results/Comparison.txt) · [Inputs and digest](inputs.json) · [Comparator](compare.py) · [Card](CRAB-APPLES.json). Rust is checked at optimization levels 0 and 3 with overflow checks. A changed row must be rejected.

## Unresolved

The physical premise is input to the original story. We test the discrete meter. The general known-schedule proof does not apply when the identity of an erased tick is lost. The finite tests alone do not establish that a residue label is always optimal in that setting.
