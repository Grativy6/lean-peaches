# The distance behind 54

15 December 2026 · Hearthline Room B for Chris · [Earlier switches](../CARRY.md) · [Pencil test](TRY.md) · [Play Four threads](index.html) · [Proof and replay](MAP.md)

Start at either **Green** number, 10 or 94, for free. Visit a **Quiet** number from 13, 40, 41, 52, 90. Pay the absolute distance for every move. You might be asked for a Green number again, then a Quiet one, and so on. Keep asking what you saw **at visit two**.

Suppose you save only 10 → 13 and 94 → 90. A cheap trip on each end sounds like a good deal. It works for the next 53 switches. At 54, give yourself **219** to spend.

| Original second stop | Best route | Cost |
|---|---|---:|
| 13 | Start at 10 and shuttle to 13 and back | 55 × 3 = 165 |
| 90 | Start at 94 and shuttle to 90 and back | 55 × 4 = 220 |
| 40 | Go 10 → 40 → 10, then shuttle on the cheap side | 60 + 53 × 3 = 219 |

The short list tells you the second number had to be **13**. The trip through **40** still fits. It spent more up front to get back to the cheaper end.

At 53 switches the two competing trips both cost 216. A tie is safe. We preserve the verdict at every budget, meaning **nothing fits**, **one specified answer is forced** or **the answer is open**. We do not preserve the full list of possibilities. Only the starting trips are shortened. Every later stop stays available.

## Change one number

The [original seven stops](https://github.com/Grativy6/lean-peaches/blob/8355e45d70c95d2602e2ffba03d2dc7d7fcde966/examples/two-primes/CARRY.md#how-late-can-the-first-mistake-be) share the aligned signs −, −, −. Moving a stop forward by any whole number of laps of $1463 = 7 × 11 × 19$ preserves the original square data, signs and both request labels. A label such as 40 travels with its number. The cost follows the actual position.

| Keep 10, 13, 90 and 94 fixed | First error of the pair | Budget exposing it |
|---|---:|---:|
| Leave 40 in place | 54 | 219 |
| Move 40 one or more laps, leave 41 | 56 | 227 |
| Move both 40 and 41 one or more laps | Never | — |

Move 52 as many laps as you please in any row. The result stays the same. At its original position, 10 → 52 → 10 costs 84, exactly the same as 94 → 90 → 10. From then on, both can take **the very same trip**. Moving 52 farther away cannot improve it. [All shifts in Lean, line 119](SevenStops.lean)

These experiments replace selected representatives. Enlarging a cap on the original source list could add new candidates. A matching reading also gives no authority to identify two actual sources.

## The midpoint rule

Now keep all seven names **in their old order**, while allowing the positions to vary. Measure from the left Green.

| Distance | Definition | Original |
|---|---|---:|
| $a$ | 10 to 13 | 3 |
| $b$ | 90 to 94 | 4 |
| $c$ | 10 to 40 | 30 |
| $D$ | 10 to 94 | 84 |

Assume $0<a<b<c$. The pair 13 and 90 misses a verdict **exactly when** the first omitted point is strictly before the midpoint and enough switches have passed.

- If $2c ≥ D$, it never fails.
- If $2c < D$, the first bad number of further switches is $\lfloor 2(c-a)/(b-a)\rfloor$.

Here is the calculation. Say $n≥1$ switches follow the first trip. A visit to 13 needs $(n+1)a$. Among its rivals, staying at the right costs $(n+1)b$. Crossing straight through 90 to the left costs $D+(n-1)a$. A left detour through 40 costs $2c+(n-1)a$.

Why do these suffice? Any trip using both Green stops pays at least $D$ on a pair of legs joining them. Shuttling all other legs costs at least $a$ each. A rival trip using only the right Green pays at least $b$ per leg. One using only the left Green pays at least $c$ on both its first legs. All three lower bounds are attained. At $n=0$, the cheapest rival already costs $b$.

The third trip must **strictly beat both** saved routes. This requires $2c<D$ and $(n+1)(b-a)>2(c-a)$. Taking the first integer $n$ gives the floor. If $a=b$, the two cheapest shuttles tie forever. The shift experiment above can break the order, so it uses the [general price calculation](PRICES.md).

[Lean criterion, line 120](OnTheLine.lean) · [Measure whether and when](PROBES.md) · [Outside the interval](PRICES.md#the-bridge-matters)

## Five stops can wait arbitrarily long

Leave out 41 and 52 altogether. Put Green at 10 and $3m+4$, Quiet at 13, $m+10$, $3m$, for $m≥30$. Now $a=3$, $b=4$, $c=m$, $D=3m-6$. The first error occurs at $2m-6$. Choosing $m=30+1463k$ keeps the five original signals. This reduces the [public waiting example](https://github.com/Grativy6/lean-peaches/blob/8355e45d70c95d2602e2ffba03d2dc7d7fcde966/examples/two-primes/Delay.lean) to five stops.

With just one Green, every Quiet trip that continues must come back to it. The ordering of rivals is then fixed by their first fare. With at most two Quiet stops, saving the leader and a cheapest different answer already suffices. So five stops are the minimum for this delayed failure under the two fixed menus. [Lean controls, line 7](Controls.lean)

## How much to save

With two Green stops, **three starting trips always suffice**. With $m$ Green stops the sharp general answer is **$m+1$**. Even a single yes-or-no question about visit two can need all of them. [Try the three-Green example](GROWING.md).

We count switches after the targeted visit. In a metric, a run of repeated requests can stay put at no charge. Contracting intermediate moves cannot raise the fare by the triangle inequality. Keep the targeted visit itself fixed. The Lean results here price switches directly. The contraction argument extends them to later repetitions on the line. Changing future menus, the target or the price rule calls for a fresh check.

[Map and replay](MAP.md) · [Original rows and withdrawals](../../remainders/ORIGINALS.md)
