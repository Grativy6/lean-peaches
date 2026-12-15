# Packing more choices into the same old answer

[Statement](README.md) · [Upper bound](bound.md) · [Concrete shorter line](finite.md) · [Constructor](lines.py)

Let $N$ count ticks, $m\ge2$ be fixed, and $g=k+1$ where the global ignored-turn allowance $k=o(N)$. A constant-exclusion report answers all return queries, including deletions, on every allowed clock. We give families of different new reports sharing one such old report. The construction is about which questions a record can answer. It makes no assumption that a physical detector can change the past.

## One change

Choose a proportion $0<x<1$. Put $xN+o(N)$ data ticks into $b$ nearly equal ordered blocks. Immediately after **each** block insert $g$ Ben entrances and then $g$ Alice entrances. Alice is person 1 and Ben is person 2. After the blocks place $m-2$ common stages of $g$ ticks each. Finish with $(1-x)N+o(N)$ terminal ticks. Take $b\to\infty$ with $bg=o(N)$, for instance $b=\lfloor\sqrt{N/g}\rfloor$. Rounding and entrances then cost $o(N)$ ticks.

In increasing index order give each data tick these fixed routes.

- To any data tick **in a later block** or to any terminal, give it $g$ paths through its own block’s Alice entrances. Both legs are Alice’s.
- To any terminal, give it $g$ paths through its own block’s Ben entrances. The first leg is Ben’s. Starting from that entrance the names on successive legs are $2,3,\ldots,m$, in order, through the common stages and ending at the chosen terminal. Stay in the same numbered lane throughout. For two people there are no common stages.

Now make every direct turn to a later data block independently absent or Alice’s alone. Make every direct turn to a terminal independently absent, sole to any of the $m$ people, or supplied by everyone. Add no other turns. Every name supplies at least one fixed turn.

**Same old answers.** With Alice in, every possible variable turn has $g$ fixed replacements that share no turn names. With Alice out, variable turns between data blocks vanish, and all variable turns to terminals have $g$ Ben-entrance replacements. Any $k$ deletions leave a path for every active variable turn in the fixed graph. Sharing a stage between routes for different endpoint pairs is harmless. Replacements are tested for the same deletion set, and no route is consumed when used.

**Reading all the choices.** For an internal variable turn ending at $j$, exclude Alice until just before $j$ and Ben afterwards, starting at $j$. All earlier Alice first legs disappear. Ben entrances lead only to the far end. The shifted pressure jump for this pair reads the bit.

For a terminal turn with desired final exclusion $f\ne1$, exclude Alice through the last block’s entrances, then $f$. All inter-block first legs and Alice entrances disappear, and every Ben path loses its required stage. For final Alice, exclude Ben just through the Ben entrances of the starting block, then Alice. That cuts off the Ben route at the start, Alice entrances next, and every possible later data destination. There are no turns within a data block or leaving a terminal. Thus each query tests only the direct response. Running through all final exclusions distinguishes the $m+2$ states.

Write $w=\log_2(m+2)$. Pairs in the same block cost only $O(N^2/b+N)=o(N^2)$ positions. The log count of distinguishable reports behind a single old report is therefore
$$
 [x^2/2 + w x(1-x)]N^2+o(N^2).
$$

## Unrestricted changes

Also connect each Ben entrance directly to every later data block by a Ben turn. Allow **any** sole supplier or absence on each variable inter-block turn, giving $m+1$ options. Both systems now protect inter-block turns under every constant exclusion, as well as protecting the terminal turns. For any one source and desired endpoint, disable every earlier first leg from that source by choosing its sole supplier at the appropriate visit. Skip earlier terminals since they have no outgoing edges. The last exclusion is still free.

There is no circular dependence on the unknown log. Read destinations for a fixed source from earliest to latest. All earlier first legs needed to choose the schedule are fixed by the construction or already decoded. Equivalently compare two logs at their first difference in the same row. One common schedule separates them. The evidence is an answer table supporting fresh questions, not a single run in which somebody anticipated the later results.

Putting $u=\log_2(m+1)$, the new leading coefficient is $u x^2/2 + w x(1-x)$. Both cases maximize
$$
 v x^2/2+w x(1-x),\qquad x_*=\frac{w}{2w-v},\qquad
 C(v)=\frac{w^2}{4w-2v},
$$
with $v=1$ for one switch and $v=u$ for unrestricted switches. These match the respective upper bounds.

## When changes grow proportionally to the line

Here is a further lower bound, and a sufficient allowance for the unrestricted coefficient. It does not identify the smallest such allowance. Let $\liminf r/N\ge\rho>0$ and $\gamma=(m-1)/(m+1)$. In the second construction give only the **last** $\alpha N$ data destinations all $m+1$ options, with $0<\alpha<\min(x,\rho/\gamma)$. Earlier inter-block destinations keep the two options absent or Alice.

For a fixed source, the earlier binary prefix needs one constant exclusion. For its flexible suffix of length $l\le\alpha N+O(1)$, erase zeros from the word of required exclusions. Repeating a choice through gaps means the cost of the suffix is just the number of changes between its successive nonzero letters. The source's two entrance groups and the desired final exclusion add at most a constant number of changes. The same bound holds for every prefix needed during decoding.

For a uniform word there are on average $lm/(m+1)$ nonzero letters. Given their positions, each consecutive pair of their names differs with probability $(m-1)/m$. So the expected change count is at most $\gamma l$. Since $\gamma\alpha<\rho$, a positive fraction independent of $N$ fits the remaining budget for each row. Indeed the fraction exceeding a positive budget is bounded by the mean divided by the budget. Keeping only admissible rows therefore loses at most $O(N)$ bits in total. This uses a counting distribution only. There is no random choice or probability of failure in the resulting decoder.

The flexible pairs occupy $(x\alpha-\alpha^2/2)N^2+o(N^2)$ positions. Taking $\alpha$ up to its limit gives the lower coefficient
$$
 \max_{0\le x\le1}\left[
 w x(1-x)+\frac{u x^2}{2}
       -\frac{u-1}{2}\left(x-\frac{\rho}{\gamma}\right)_+^2\right].
$$
At the one-change optimum this is strictly larger than $C(1)$ for every $\rho>0$. At $\rho\ge\gamma w/(2w-u)$ it reaches $C(u)$, so the upper bound settles this whole upper range too. The exact tradeoff in between remains open.

For a direct finite check the number of length-$l$ words with $h>0$ nonzeros and $a$ changes between them is
$$
 \binom lh\,m\binom{h-1}a(m-1)^a.
$$
Choose positions, the first name, the changes and each next different name. The all-zero word is extra. [Independent enumeration](count.py) checks this through length seven for two, three and four names.
