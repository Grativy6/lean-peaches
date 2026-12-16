# Check any shortest schedule

[Worked example](README.md) · [Proof map](MAP.md) · [Finite implementation](check.py)

Fix integer $m\ge4$. The universe is 0 through $4m+1$, with a different complementary pair omitted by each of three designs. The left gaps are $1,m,2m$. Exactly $m+1$ consecutive entries in the stored order vanish. A reader gets only the replies to a fixed schedule. Each question tests membership in the same remnant. Take $g=e+2f+1$ for up to $e$ visible blanks and $f$ wrong replies.

A successful schedule of length $4g$ is shortest. Let $c(x)$ count how often it asks about $x$. The following conditions together are [necessary and sufficient](AllDistances.lean).

## Count the positions

All $4g$ questions must be in the range $1$ through $4m$. Write $L$ and $R$ for the counts summed over these inclusive intervals.

| Count | First interval | Second interval |
|---|---|---|
| $L$ | $2$ to $m-1$ | $m+2$ to $2m-1$ |
| $R$ | $2m+2$ to $3m-1$ | $3m+2$ to $4m-1$ |

Each expression below is exactly $g$.

$$
c(1)+c(2m)+R,\quad c(4m)+c(2m+1)+L,\quad
c(m)+c(3m),\quad c(3m+1)+c(m+1).
$$

The central counts obey $c(2m)\ge L$ and $c(2m+1)\ge R$. The four checks at the quarters can be written as

$$
c(m)+\min(c(2m-1),c(3m+2))\ge g,
$$

$$
c(3m+1)+\min(c(2m+2),c(m-1))\ge g.
$$

## Check the edges

For each integer $t$ from $m+1$ to $2m-2$ inclusive consider three pairs

$$
(t,t+1),\qquad(t+m+1,t+m+2),\qquad(t,t+m+2).
$$

For every such pair $(x,y)$ require

$$
c(1)+c(4m)+c(x)+c(y)\ge g.
$$

When the ends supply at least $g$, every edge passes automatically. Otherwise the edges record where the schedule must make up the missing differences.

## Why only those pairs?

The proof first deals with any two histories differing at a quarter position. [Corners](Corners.lean) shows where a second disagreement can occur if a quarter is underrepresented. The remaining comparisons are A against C. When a question at a central position suffices, the count inequalities above apply. Otherwise A has lost both central addresses and C's cut lies between the quarters.

Let $t$ be the first stored index of that C cut, starting at zero. If A starts later, at least the two left positions differ. If A starts earlier, at least the two right positions differ. Equal starts leave a diagonal pair. [Slide](Slide.lean) checks all three cases. Conversely, [Windows](Windows.lean) chooses starts differing by zero or one so that each of those edges is necessary.

At six visits there are 42 such edges. This is a test on counts, independent of the order the questions are sent in. The reader still needs the correct correspondence between each question and its reply.
