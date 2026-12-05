# Can the turn pay for a bigger window?

At cutoff 17 the original row fits the first 17 readings. Build a second row that fits the first 34. For each remainder label, average its two weights, counting an absent label as zero. The new row still fits the first 17. It earns a larger window and lowers the total charge even after paying for every extra cell.

| At cutoff 17 | Cells or charge |
| --- | ---: |
| Old window → new window | 145 → 292 |
| Bill on the original row | 0.033488208 |
| Saved on the original 145 cells | 0.013844569 |
| Spent on the 147 added cells | 0.002074745 |
| Net saving | 0.011769825 |
| Bill on the new row | 0.021718383 |

The decimals above are rounded. The signed difference of the two bills is positive by exact rational arithmetic. The squared bill drops from about 0.001121460 to 0.000471688 against an allowance of 18. At this cutoff both rows already pass. [Exact receipts](../checks/paid-window-results.json) · [Lean checks](PaidWindowCheck.lean)

## What the average buys

Let $b_H$ denote the balanced Möbius row and $m_H=(b_H+b_{2H})/2$ the new row. The cutoff stays at $H$ for both bills. A cell at address $k$ charges $(1-r(k))^2/[k(k+1)]$. Compute the amplitude $A(r)=1+\sum_d|w_d|$, taking absolute values **after** combining weights at shared labels. The window length is the larger of $H$ and $\lceil A(r)^2\rceil$.

Through address $H$, both rows read one. From $H+1$ through $2H$, the longer row still reads one, so the midpoint halves the old error and pays exactly one quarter of the old charge. Beyond $2H$ the two errors can reinforce or cancel. At any common window length $n$, their difference has an exact price. Writing $B_n(r)$ for the charge through address $n$,

$$
4 B_n(m_H)=2B_n(b_H)+2B_n(b_{2H})
-\sum_{k=1}^{n}\frac{(b_H(k)-b_{2H}(k))^2}{k(k+1)}.
$$

To compare rows in their *own* windows, subtract the new cells’ charge from the saving on the old cells. This gives a test that can fail. At cutoff 7, shifting weights by $-3/64$ at label 8 and $+6/64$ at label 16 saves on the original 37 cells. The two extra cells cost more than the saving. At cutoff 3, the corresponding move of $-1/6$ at label 4 and $+1/3$ at label 8 buys a fifteenth cell for $1/8640$ and still clears $6919/786240$. The original adjacent pair also works at 17. A turn of $+1/40$ on labels 20 and 21 buys 26 cells and saves about 0.000954 net. The midpoint in the table changes several labels. [Ledger and formulas](PaidWindow.lean) · [Worked examples](PaidWindowCheck.lean)

## How far the result travels

Lean proves that the midpoint **strictly enlarges the window at every positive cutoff**. For $H\ge512$, the number of extra cells plus one exceeds $H^2/384$. The proof counts squarefree labels near $2H$ whose half weights carry a price. More generally, suppose any row fitting the prefix has finite bill at most $D\sqrt{H+1}$, and its extra cells plus one are at most $C(H+1)^{3/4}$. On the same cutoffs the original bill is at most $(2D+32C^2)\sqrt{H+1}$. This allows the multiplicative constant to change. The midpoint grows fast enough to escape that restriction. [Window growth](DyadicGrowth.lean) · [Transfer inequality](WindowInvestment.lean)

The fixed midpoint paid for its larger window at every cutoff from 1 through 256 and at 512, 1024, 2048 and 4096. Four additional tests chose one cutoff in each intervening band by the largest increase in the squared Möbius slope weighted by its anchor label. These choices used the endpoint coefficients before measuring the bills. All four paid at 333, 709, 1648 and 2446. At 4096 the window grew from 6,289,399 to 14,112,864 and the total bill dropped from about 0.038840 to 0.027381. Both rows passed even the stronger check $(B+1)^2\le H+1$ at each of the 264 cutoffs. The one-unit tail enclosure then also covers the square of the whole energy at those cutoffs. [Integer enclosures and controls](../checks/paid-window-results.json)

At 17 a separate calculation compares the two **complete infinite energies**. Direct modular arithmetic on 131,072 cells gives a signed gain of at least $13\,969\,707/10^9$ on that prefix. A bound on the midpoint error limits any future loss to $2601/(4\cdot131073)$. The whole saving therefore exceeds 0.009. Lean proves the general tail inequality and checks a second whole-energy example at cutoff 3. [Independent residue calculation](../checks/test_paid_windows.py) · [Tail proof](PaidWindow.lean)

## Replay

From the repository root with Python 3 and the pinned Lean toolchain:

~~~sh
python3 checks/paid_windows.py 17
python3 checks/test_paid_windows.py
python3 checks/test_paid_windows.py --record-sweep sweep.json --challenge --output controls.json
sh checks/replay_paid_windows.sh
~~~

Chris Pang asked whether a turn could finance an intentionally larger window. Hearthline developed and checked these comparisons on Dust on 5 December 2026. The input row follows the classical balanced Möbius construction. [Previous signed-turn result](SIGNED-TURN.md) · [Báez-Duarte, eq. (1.14)](https://arxiv.org/pdf/math/0011254v1#page=4)

## Unresolved

The [next worksheet](TAIL-CANCELLATION.md) bounds the complete tail at every cutoff through 65,536 and measures exactly what opposite signs save. Its doubling theorem addresses the growth rate up to constants.

The square-budget target requires $B(m_H)^2\le H+1$ at arbitrarily large cutoffs. The open estimate is the accumulated squared error after address $2H$, where neither constituent has to read one. Proving the late square bound would rule out zeta zeros with real part greater than $3/4$. The full RH route asks for arbitrarily late witnesses for every positive integer power. [Conditional square theorem](PaidWindow.lean) · [Full target](../CleanPeaches/FiniteWindow.lean)
