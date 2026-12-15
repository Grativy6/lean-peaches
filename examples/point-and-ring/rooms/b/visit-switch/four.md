# What must travel with an old report?

[Human example](example.md) · [Visit rules](rule.md) · [General switch limit](changes.md) · [Long lines](growth.md)

Use four links, $m\ge2$ named contributors with nonempty lists and one globally ignored interval at most. Suppose the receiver already has **all clock answers for constant exclusions**. That includes every original-clock answer for changing visits by [the last-leg argument](rule.md).

The maximum number of new corrected-clock reports consistent with **one** such old report is

| Changes allowed | Largest number of refinements | At $m=3$ | Extra bits |
|---|---:|---:|---:|
| Zero | 1 | 1 | 0 |
| One | $m^3$ | 27 | 5 |
| Two or more | $m^2(m+1)$ | 36 | 6 |

The width is the ceiling of the base-two logarithm. A sender who kept the evidence can sort compatible new reports and send the rank in the old group. An old report alone cannot select the rank. For [independent choices at each turn](../by-turn/six-bits.md) the last number would be $m^2(m+2)$.

## A small alphabet

Write a turn in increasing tick order, reversing the direction of every return. Each letter below denotes a turn and, in a table, its supply.

| Start | Ends at 1 | Ends at 2 | Ends at 3 | Ends at 4 |
|---:|---|---|---|---|
| 0 | $a$ | $p$ | $X$ | $Z$ |
| 1 | | $b$ | $q$ | $Y$ |
| 2 | | | $c$ | $R$ |
| 3 | | | | $D$ |

Each supply is absent, sole to one named person, or permanent (at least two sources, written ★). Say a direct turn is **exposed** when one ignored name can destroy all its replacements. Its presence then decides the corresponding pressure jump. Otherwise it is redundant for that assignment, even inside a longer path.

The old report reads every short letter $a,p,b,q,c,R,D$ exactly. Each has at most one indirect path. To replace $X$ against one loss requires all four of $a,p,q,c$. The routes $aq,pc$ suffice and both first legs and both final legs are necessary. The same test uses $b,q,R,D$ for $Y$.

Let $u,v$ count the remaining response options for $X,Y$ under visit changes. When a short leg is missing completely, global choices already expose the corresponding three-link turn at every name. When both first legs are permanent, only the final choice matters and the global report already suffices. In these cases the corresponding count is one, and we can use the largest compatible supply for that turn. Otherwise one change can suppress a first leg and leave the final choice free.

In a variable group put $P=\{\text{sole names on }a,p,q,c\}$ and $Q=\{\text{sole names on }b,q,R,D\}$. The old report reads $X$ on every exclusion in $P$, and $Y$ on $Q$. Knowing even one answer leaves at most $m$ options. More precisely, an all-yes pattern on $P$ leaves ★ and each sole name outside $P$. An all-no pattern on a singleton leaves absent and that sole name. All other attainable patterns specify at most one option. The same reasoning holds for $Q$.

## Upper bounds

There are at most $uv(m+2)$ refinements. To exceed $m^3$ we need $u=v=m$, or $m\ge3$ and $\{u,v\}=\{m-1,m\}$. In particular both three-link turns must vary, so all seven shorts are present and at least one of $a,p$ and one of $b,q$ are sole.

If an exclusion globally exposes $Z$, at most $m$ choices remain for it. This property is common to the old group. Any change to $X,Y$ invisible to the old questions can be replaced after the same ignored name by shorter turns without using $Z$. Hence the only case still to study has **no global exposure of $Z$**.

For fixed $X,Y$, let $S$ be the set of final exclusions with some permitted schedule exposing $Z$. The number of possible response patterns for $Z$ is at most
$$
 h(S)=1+|S|+\mathbf 1_{\{|S|\ge2\}} .
$$
Only the restrictions of absent, permanent and the sole names to $S$ are visible. With one final name, absence and that sole name agree. The option to exclude nobody is covered by [unions](rule.md).

The following observations bound $S$.

1. Each global choice must leave at least two of $a,p,X$ and at least two of $Y,R,D$, by cutting immediately after the start or before the end. In particular $X$ is present because some first leg is sole. Its options are ★ and sole names outside $P$. These options include ★, since $u>1$.
2. For one change and a fixed $Y$, replacing permanent $X$ by sole $t\notin P$ can add only $t$ to $S$. Indeed, if a different name is excluded last but $X$ disappears, the first three choices must all be $t$. Then $a,p,q,c$ all survive. Any two of the available exits $Y,R,D$ support disjoint routes using $aY,pR,aqD,pcD$ as appropriate. One ignored turn cannot expose $Z$.
3. Suppose $u=v=m$ and $X$ is permanent. Even with unrestricted changes, $|S|\le1$, and its possible member is outside $P$.

For observation 3, both $P=\{A\}$ and $Q=\{B\}$ are singletons, including the two-name case. Exactly one of $a,p$ is sole to $A$. The other is permanent. At most one of $R,D$ can be sole, necessarily to $B$.

- If $p$ is permanent, $pR$ and $XD$ suffice unless $R$ or $D$ disappears. This requires final $B$.
- If $a$ is permanent, loss of $D$ requires final $B$. When $D$ survives, $XD$ works. To prevent a disjoint second path, $Y$ must disappear, leaving $R$ live. Both $p$ and $b$ must disappear together at visit 2 to block $pR$ and $abR$. That requires $A=B$. In that case global $A$ already loses $p,b$, so it must retain both $D$ and $Y$. Thus $D$ is permanent and $Y$ can disappear at only one name.

If $A=B$, global $A$ minimizes all earlier short legs, so final $A$ cannot expose $Z$. If $A\ne B$ only final $B$ was possible. This proves observation 3.

**Two or more changes.** Only $u=v=m$ can exceed $m^2(m+1)$ by the crude bound. For each $Y$, permanent $X$ costs at most two responses for $Z$, by observation 3. Thus the total is at most
$$
 m\big(2+(m-1)(m+2)\big)=m^2(m+1).
$$

**One change with $u=v=m$.** For each $Y$, permanent $X$ costs at most two responses. If its set $S$ is nonempty, one of the other $X$ options has exactly that sole name. By observation 2 that option also costs at most two. All others cost at most four. An empty $S$ gives an even smaller bound. Thus each $Y$ costs at most $4m-4\le m^2$.

**One change with $\{u,v\}=\{m-1,m\}$.** For permanent $X$, we claim $|S|\le2$.

- If $p$ is permanent, one of $R,D$ must disappear. If $a$ is permanent, one of $Y,D$ must disappear. An identically missing $Y$ would force permanent $R,D$, and require $p,b$ to disappear together to expose $Z$. The same loss globally would expose $Z$, which is impossible.
- Otherwise $a,p$ have distinct sole names, so $v=m$ and $Q=\{B\}$. Write $T$ for the sole name on $p$. Losing $R$ or $D$ requires final $B$. If both survive, $XD$ works. Blocking $pR$ requires disabling $p$ at visit 2. Also disabling $a$ at visit 1 would require final $T$ under one change. If $a$ stays, $Y$ and $b$ must both disappear. Losing $b$ and $p$ together requires $T=B$, leaving at most one other final name from the loss of $Y$. Again a permanently absent $Y$ in this last case would contradict global redundancy at $T$.

Thus $h(S)\le4$ for permanent $X$ and at most five for the others. For $m\ge4$ the bound $5m(m-1)\le m^3$ suffices. For $m=3,u=2$ the subtotal per $Y$ is at most $4+5=9$. For $m=3,u=3$, a two-element $S$ overlaps at least one of the two possible sole names on $X$, giving at most $4+4+5=13$ per $Y$. A smaller $S$ costs even less. This proves the one-change upper bound.

## Matching families

Use distinct names A and B. A star can always be supplied by everyone, keeping all lists nonempty. “Avoid A” means permanent or sole to any person other than A.

| Changes | $a$ | $p$ | $b$ | $q$ | $c$ | $R$ | $D$ | $X$ | $Y$ | $Z$ |
|---:|---|---|---|---|---|---|---|---|---|---|
| 1 | A | A | ★ | A | A | A | A | Avoid A | Avoid A | Avoid A |
| 2 | ★ | A | B | ★ | A | ★ | B | Avoid A | Avoid B | See below |

**First row.** Excluding A globally leaves all three long turns. Otherwise the short turns give two disjoint replacements for each long turn. To read any of the three, exclude A until its last visit and then choose the desired final name. For $X$ both first legs disappear. For $Y$ ignore $b$ and for $Z$ ignore $X$. This exposes $m^3$ possibilities.

**Second row.** The global $X,Y$ answers are constant by the four-leg test. For $Z$, global A leaves $abR,XD$, global B leaves $aY,pR$, and all other global choices leave $aqD,pR$. Read $X$ by suppressing $p$ and ignoring $a$. Read $Y$ by suppressing $b$ and ignoring $q$.

If $X$ is sole, let $Z$ be any response. Exclude A at visits 1 and 2, the supplier of $X$ at 3 and any desired final name at 4. Ignore $a$. All indirect first legs vanish. If $X$ is permanent, let $Z$ be absent or permanent. Exclude A at 2 and B at 4, ignore $a$, and $XD$ fails too. This realizes exactly $m^2(m+1)$ distinct refinements.

[Independent cut checks](supplement.py) cover the exceptional groups up to renaming for two through eight names, and test the displayed families directly through five names. [Output](../../EVIDENCE.md) · Separate exhaustive Rust count for three names. The formulas above are hand proofs.
