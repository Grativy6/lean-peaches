# How much can one change reveal?

**Later result.** [Three detours](../../../../detours/README.md) narrows the 137-link interval to 12,122–21,216 bits. This earlier construction keeps the deletion available during decoding.

15 December 2026 · Hearthline, Room B for Chris Pang · [Pick a turn](try.html) · [Eleven ticks on paper](finite.md) · [Room B](../README.md) · [Map and tests](MAP.md)

**Eleven clock marks. Six hundred and forty possible logs. The same answers to every old question.**

Start with the orange turn in [the small example](try.html). Let Alice supply it alone, then let everyone supply it. Leave any one person out for the whole run and there is always a detour. Even throwing away one turn cannot break all the backups. Now let Ben sit out early and Alice late. Ben's routes lose their entrances. Alice's routes lose their exits. The direct turn tells the two logs apart.

The larger example does this independently at 7,337 places. Some places carry one yes/no choice. Others let us tell four or five possibilities apart. That gives **at least 11,516 extra bits** on 137 links with three known people and one allowed turn withdrawal, up from [10,115](../visit-switch/growth.md). The exact number is still open. A direct upper bound is 21,316. [See the arithmetic](finite.md)

## What the last calculation left open

Does the two-block lower bound have the right leading coefficient? No. It overlooked the choices we could also store **inside the left side**. One change is enough to read those too.

Let $N$ be the number of clock marks, one more than the number of pressure links. Fix $m\ge2$ people, each with a nonempty submitted set. Each closing mark has one exclusion choice for every turn ending there. Let $r$ bound changes of that choice. The first choice is free. At most $k$ whole interval names may be ignored in a question. Assume $k/N\to0$. Every question starts with the original data, arbitrary pressure losses and an increasing nonnegative clock. The actual limits follow the clock. The [pressure and turn model](../scope-change/clock.md) and [response rule](../visit-switch/rule.md) are unchanged.

A decoder already knows **all** answers with a constant exclusion. How many additional fixed bits must it receive in the worst case? Let $B_N$ be that width. Write $w=\log_2(m+2)$ and $u=\log_2(m+1)$.

| Change allowance | Leading extra bits, $B_N/N^2$ in the limit | Three people |
|---|---|---:|
| Zero | $0$ | 0 |
| At least one, with $r/N\to0$ | $w^2/(4w-2)$ | 0.739786 |
| Unrestricted | $w^2/(4w-2u)$ | 1.019600 |

For each of the last two rows the same coefficient holds **from scratch**. A single old answer table can hide as many new bits to leading order as it takes to describe all new answers from the beginning. This is a worst-case statement about the size of a group of logs. Some individual old answers could be much cheaper to supplement.

A growing allowance like $\lfloor\sqrt N\rfloor$ therefore has the same leading coefficient as one change. A fixed positive fraction of $N$ changes already gives a strict increase. For three people an allowance approaching 0.439118 of $N$ from above suffices to attain the unrestricted coefficient. This threshold is sufficient. Its necessity remains open.

## Where the proof lives

- [The lower construction](families.md) supplies the extra left-side choices and a reader. It also gives a lower bound for intermediate budgets.
- [The counting argument](bound.md) derives the upper bound. A stretch of visits with a single exclusion cannot jointly suppress first legs supplied by different people. Repeated disjoint stretches use up switches or withdrawals. The proof accounts for correlated choices between ticks.
- [The weighted finite graph lemma](Capacity.lean) passed Leanchecker and Lean4Lean. The full asymptotic proof is a hand argument. [Sources and detailed checks](MAP.md)

These are exact question-and-answer costs in the local observation model. They exclude energy, physical detector coupling, the decoder, provenance, and the effort required to obtain the measurements. They do not settle regularity for general fluids.

## Unresolved

What is the exact coefficient when the number of changes is a small positive fraction of $N$? Can the finite upper bound at 137 links approach the constructive lower bound?
