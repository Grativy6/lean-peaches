# How many trips can a yes or no need?

[The original puzzle](README.md) · [Price calculation](PRICES.md) · [Replay](MAP.md)

You have to save some of the original ways of getting here. Later someone will give you a string of requests and a budget, then ask **was the second stop even?**

Try these three little neighborhoods. Start free at any Green. Pay distance. Go to a Quiet number. Keep every later menu intact.

| Green | Odd Quiet | Even Quiet |
|---:|---:|---:|
| 10 | 15 | 18 |
| 110 | 113 | 120 |
| 210 | 211 | 226 |

At budget 1 with no further requests, only 211 fits. That forces you to save it. Now try the other rows. The three right-hand columns price the cheapest trip through each possible **even** second stop.

| Further switches | Budget | 18 | 120 | 226 |
|---:|---:|---:|---:|---:|
| 1 | 16 | **16** | 20 | 32 |
| 5 | 32 | 36 | **32** | 36 |
| 9 | 40 | 56 | 44 | **40** |

For the middle test start at 110. Go to 120 and back for 20. Four more legs between 110 and 113 cost 12. Total 32. Starting with 18 is cheaper at first, but its shuttle costs 5 a leg. Starting with 226 buys a shuttle at 1 a leg, but the first round trip costs 32 by itself. No jump between neighborhoods fits.

At each test the 210 ↔ 211 shuttle also fits. The full answer is open. Erase just the bold witness in that line and you get **odd** with complete confidence. Keep 211, 18, 120 and 226 and you have enough for every continuation.

## One rival for each way out

Take any nonempty finite Green and Quiet menus. Fix one question $h(x)$ about the first Quiet visit. A row means a real Quiet stop with its cheapest incoming trip. The charge for a crossing is the same in either direction.

1. Save the Quiet end $u$ of a cheapest crossing. Repeat this crossing whenever the request changes. If any trip fits, this one fits.
2. For each Green $g$, pick a rival $y$ with $h(y) ≠ h(u)$ minimizing $p(y) + d(y,g)$, where $p(y)$ is its cheapest incoming fare. If there is no rival, step 1 suffices.
3. Save the chosen rows, counting repeated choices just once.

Suppose some rival $x$ fits. If it next returns to Green $g$, the row saved for $g$ can reach it just as cheaply and copy every remaining step. If the trip ends immediately, use a $g$ which gave $x$ its cheapest approach. Then

$$
2p(y) ≤ p(y) + d(y,g) ≤ p(x) + d(x,g) = 2p(x).
$$

So one of the saved rivals already fits, even before we know the next request. With $m$ Green stops **at most $m+1$ original Quiet rows suffice**. [Lean selection and guarantee, line 75](ManyGreen.lean)

The shorter list need only preserve impossibility, a forced answer with its value, or an open question. If the customer later changes the question or removes a source, run the selection again. The proof uses the original future menus throughout.

## As many as you please

Here is a family where the extra row per Green really is necessary. One lap is 1463. Use two laps $H=2926$ to keep parity too. For $0≤j<m$ put

$$
g_j=10+10Hm^2 j,\qquad a_j=3+H(m-1-j),\qquad b_j=30+H(m+j^2).
$$

Green $g_j$ has an odd Quiet neighbor $g_j+a_j$ and an even one $g_j+b_j$. Every Green has the old signal of 10. Every odd Quiet has the old signal of 13 and every even one that of 40. Both original request schedules still work on the selected representatives. [The three signals, line 12](SevenStops.lean)

The last odd neighbor alone fits a first fare of 3. To force even neighbor $j$, ask for $4j+1$ further switches at budget $B_j=2b_j+4j a_j$. The groups are so far apart that a crossing between groups exceeds the budget. Indeed $b_{m-1}=30+H(m^2-m+1)$ is the largest offset and

$$
10Hm^2-b_{m-1} > 2b_{m-1}+4(m-1)a_0 ≥ B_j.
$$

A trip through even neighbor $k$ in its own group returns immediately and then takes the cheap shuttle. Expand the difference of the two prices.

$$
2b_k + 4j a_k - B_j = 2H(k-j)^2.
$$

It vanishes precisely at $k=j$. Every other even rival costs too much. The cheapest odd shuttle still fits. So **every one** of those $m$ even rows is needed, alongside the cheapest odd row. This holds for every positive $m$, with just three kinds of signal at the primes. The smaller pencil example uses different spacings and demonstrates the price mechanism alone.

[Distances and separation, line 39](BlockCosts.lean) · [Unique competitor, line 37](Sharp.lean) · [Sharp bound and matching list, line 101](Sharp.lean)

We have counted actual starting rows that can still be used as witnesses. This gives no lower bound on the size of a formula, a program, or a calculated summary allowed to stand in for those rows.
