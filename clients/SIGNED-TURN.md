# Which way does the turn help?

At cutoff **142**, put the fixed labels at 145 and 146 and turn by $+1/290$ or $-1/290$. Both turns preserve the first 142 readings and both are billed over the same 7,942 cells.

| Question | Cheaper turn |
| --- | --- |
| Which finite bill is smaller? | Negative |
| Which whole infinite squared error is smaller? | Positive |

This is the same pair of candidate rows. Changing how much of the board is charged reverses the answer. The finite signed cross term lies between −0.000324 and −0.000323. The independent infinite enclosure is recorded by the deep test; both of its endpoints are positive. The field `cheaper` compares the two opposite turns. A separate `descent` field supplies a small move that beats the original row in its own window. [Reader](../checks/turn_direction.py) · [Independent check](../checks/test_turn_direction.py)

## The all-cutoff theorem

Fix any positive cutoff $H$. Let $b_H$ be the normalized balanced Möbius row, $q=H+3$, and $p(k)=(k\bmod q)-(k\bmod(q+1))$. The turn of size $a$ changes the reading to $b_H(k)+ap(k)$. A row's window is the larger of $H$ and the ceiling of its squared amplitude. Its finite bill $B$ sums $(1-r(k))^2/[k(k+1)]$ from address 1 through that window.

**For every $H\ge2$ and every rational $\varepsilon>0$**, there is a nonzero rational $a$ with $|a|\le\min(\varepsilon,1/(2q))$ such that the turned row still fits through $H$, has exactly the baseline window, and has a strictly smaller bill. At $H=1$, every nonzero turn enlarges the window. The explicit coefficient $-1/8$ still lowers the bill, from $641/2520$ over nine cells to $113642129/465585120$ over eighteen. [Lean statements](EveryCutoff.lean) · [Fresh-client checks](TurnCheck.lean)

Chris Pang chose the adjacent moving labels and asked which way to turn them. Hearthline derived and formalized the results in this chapter on Dust. The starting row is the classical balanced Möbius construction discussed by Báez-Duarte. The theorem here concerns the coefficient-dependent finite bill defined by CLEAN PEACHES. [Earlier moving-pair worksheet](MOVING-PAIR.md) · [Báez-Duarte, eq. (1.14)](https://arxiv.org/pdf/math/0011254v1#page=4)

### How a prime settles a tie

Write $C$ for the signed cross term in the original window and $D$ for the squared displacement in that window. If the window stays fixed, the change is $a^2D-2aC$. A nonzero $C$ and room for a sufficiently small turn give strict descent. Both premises require proof.

* A prime in the upper half of the cutoff survives in the denominator of the Möbius slope. Multiplication by $H+1$ and addition of the integer part of the amplitude preserve that prime. The baseline squared amplitude lies strictly below its integer ceiling. [Window slack](TurnSlack.lean)
* In a finite window of length $W$, summation by parts exposes a coefficient at denominator $p$ equal to the change of the signed numerator from $p-1$ to $p$. If $W+1<2p$ and $p\le W$, that denominator is isolated. For a prime above the row labels and before their first full period, its jump is a $p$-adic unit. The cross term has $p$-adic norm $p$. For example, 167 divides the reduced denominator at $H=15,W=169$. [Isolated denominator](IsolatedPrime.lean) · [Application to the row](PrimeTurn.lean)
* Bertrand's theorem supplies such a prime when $2(H+4)\le W<(H+3)(H+4)$. An elementary count proves this band for every $H\ge3{,}944{,}196$. A lower bound counts squarefree addresses. An upper bound prices the fractional parts of $H/d$ in 331 bins and discards multiples of 4 and 9. It uses a finite rational inequality checked by Lean. [Uniform count](WindowBand.lean)
* A second sieve checks 684 consecutive cutoff intervals from 64 to the analytic range, using integer upper rounding and the 900-address mask for multiples of 4, 9 and 25. Each test covers every cutoff in its interval. The small windows and the exceptional prime at four are checked separately. [Coverage proof](GridCover.lean) · [Kernel computations](GridChecks.lean)

### How the reader finds the sign

For each label $d$, let $r_d(k)=k\bmod d$. Represent the baseline error as $\sum c_d(1-r_d)$. Twice its product with $r_q-r_{q+1}$ is the sum of the coefficient-weighted identities

$$
2(1-r_d)(r_q-r_{q+1})
=(1-r_{q+1})^2-(1-r_q)^2+(r_d-r_q)^2-(r_d-r_{q+1})^2.
$$

Each square has a known mean and a period involving at most two labels. Their signed means add; their error bounds add with absolute coefficients. At a first unvisited address $K$, the signed tail is enclosed by $M/K\pm V/[K(K+1)]$. The worksheet theorem identifies this quantity with the difference between the complete cross term and the literal finite head. The two whole energies differ by four times the positive half-step times the complete cross term. [Signed tail](SignedTail.lean) · [Actual worksheet and infinite-energy comparison](SignedWorksheet.lean)

The reader accumulates directed integer bounds for the visited cells. An interval crossing zero returns `undecided`. At 142, the first calculation separated the infinite sign after 524,288 cells. A second implementation used a different Möbius construction, literal residues for 1,048,576 cells, and Cauchy–Schwarz between two nonnegative tail energies. That check can discard the signed-tail forecast and still establish the positive sign. At 15 a different shortcut fails: the period mean is $175/858>0$, while the weighted 169-cell signal is negative.

## The budget for any exact-prefix row

The comparison above varies two specified labels. A separate theorem allows **every finite rational row** $r$ that reads one through $H$. Write $A$ for amplitude, $W$ for the row's own window, and $B$ for its finite bill. Write $w_d$ for the actual weight at label $d$, including zero at absent labels.

A one-address jump equals the row's total slope minus the weights at divisors of the new address. Comparing two exact prefixes and peeling off proper divisors forces identical $w_d$ at every $2\le d\le H$. The remaining slope has to replace the old anchor at $b=H+1$. Triangle inequalities give the following price:

$$
A(r)-A(b_H)\ \ge\ |w_1|+\sum_{d>b}\frac{d-b}{d}|w_d|,\qquad
|r(k)-b_H(k)|\ \le\ b\,[A(r)-A(b_H)]
$$

for every address $k$. The balanced row is the unique minimum-amplitude solution when rows are identified by their physical weights. Its integer window can still contain other rows. [Prefix rigidity, minimum and reading price](PrefixRigidity.lean)

The amplitude price implies an unconditional limit on saving, including when the new window expands:

$$
B(b_H)-B(r)\ \le\ 2H\,[A(r)-A(b_H)] < 4\,[W(r)-W(b_H)+1].
$$

Here the strict right inequality is an upper bound on the saving via the two ceilings. In particular, no exact-prefix redesign inside the minimum window can save four whole bill units. A two-sided estimate bounds the absolute difference by twelve. Thus **every** family kept in the minimum window has the baseline's arbitrarily-late polynomial growth classes up to multiplicative constants. With the classical balanced-row $L^1$ convergence from Báez-Duarte supplied as an input, the difference even tends to zero. Lean states that last assumption explicitly. [Finite bounds and exponent equivalence](MinimumWindow.lean) · [Transfer to growing windows and the limit statement](GrowthBarrier.lean) · [Báez-Duarte, eq. (1.16)](https://arxiv.org/pdf/math/0011254v1#page=4)

### Why reversing one move costs seventeen times as much

This example moves weight between the **occupied anchor 8 and the adjacent label 9** at cutoff 7. It uses a different pair from the earlier 10-and-11 worksheet. Move half the existing signed anchor slope towards label 9, or move the same amount in reverse.

| Quantity | Original | Funded turn | Reverse turn |
| --- | ---: | ---: | ---: |
| Coefficient added to the 8-and-9 difference | 0 | +1/210 | −1/210 |
| Reading at the first free address, 8 | 113/105 | 109/105 | 117/105 |
| Extra amplitude | 0 | 1/210 | 17/210 |
| Billing window | 37 | 37 | 38 |

The funded turn lowers the actual finite bill at seven. At cutoff five the cheaper amplitude move raises the bill, and its more expensive reverse lowers it. More generally, transferring any fraction of the original signed slope from $H+1$ to $H+2$ attains the global reading-price bound at the first free address. The reverse operation costs exactly $2H+3$ times as much extra amplitude for the same absolute displacement. [General optimality theorem](AnchorTransfer.lean) · [Independent checks at five and seven](WindowCheck.lean)

## Run on demand

From the repository root:

~~~sh
python3 checks/turn_direction.py 142 --max-cells 524288 --json
python3 checks/turn_direction.py 142 --target finite --json
python3 checks/turn_direction.py 142 --max-cells 0 --json
python3 checks/turn_direction.py 1000000000000000000 --existence-only
python3 checks/test_turn_direction.py --deep
sh checks/replay_signed_turn.sh
~~~

The existence lookup reads no cells and leaves the sign unevaluated. At 142, a finite-only lookup stops at 7,942 cells. Requesting the whole energy as well takes 524,288. The Python readout uses exact integers and rational bounds. Lean checks the general estimator and the all-cutoff theorem. The deep test independently replays the particular cutoff-142 arithmetic. [Exact computational snapshot](../checks/signed-turn-results.json)

## Unresolved

The [growing-window follow-up](PAID-WINDOWS.md) lets the turn buy extra cells. At 17 both the original two labels and a midpoint across two cutoffs return a net saving.

Strict descent does not quantify a saving large enough for the independent RH route. That route needs rows satisfying the required power budgets at arbitrarily large cutoffs. For the two moving labels, choosing any sequence of half-step-bounded coefficients preserves every nonnegative polynomial growth class up to constants. [Power-class comparison](TurnLimits.lean) · [Exact implication at the square budget](FirstPower.lean)
