# The price of combining two separate reports

[Summary](README.md) · [Supplementary encoder](upgrade.py) · Four-link enumeration

## Exact four-link result

Fix $m\ge2$ named contributors. Each supplied at least one turn. A turn may have several suppliers. Four pressure links can be switched independently, and a single interval name may be ignored globally. Like every other decision here, the ignored interval applies across all sources. Consider three question families.

- **Clock** allows every increasing clock, with the same person excluded everywhere or no exclusion.
- **Local** allows a different excluded name or none for each turn on the original clock.
- **Joint** allows both changes simultaneously.

Suppose Clock answers are given. The exact maximum number of distinct Joint reports compatible with that information is
$$
 \boxed{m^2(m+2)}.
$$
This maximum stays the same even if the receiver also has the complete Local answers. Consequently the fixed-width cost in either case is the ceiling of the base-two logarithm of that number.

### Upper bound

A raw local response is absent, a sole name, or always backed. There are $m+2$ possibilities. The always-backed symbol also serves for a turn filled by the [canonical rule](rule.md).

1. The Clock report determines every one- and two-link response. For each possible excluded name, isolate the direct turn by a pressure jump. A two-link interval has just one possible indirect path, which an ignored name can break. A turn that disappears for just one excluded name has that sole supplier. If it never appears it is absent. If it never disappears it is always backed.
2. A three-link turn has two routes through the two intermediate marks. There are four shorter turns in these routes. If all four are always backed the direct response is filled regardless of its actual supply. Otherwise choose a global exclusion disabling any one of the four. One lost leg leaves at most one first or one last edge of an indirect path. Ignoring that name breaks every remaining indirect path. Thus Clock tells the receiver whether the direct turn counts for this particular excluded person. A yes leaves $m-1$ other possible sole names and the always-backed state. A no leaves empty or that one excluded name. Either way at most $m$ choices remain.
3. There are two three-link turns and one four-link turn. The latter needs at most $m+2$ possibilities.

[The encoder](upgrade.py) puts those three choices in an integer with radices $m,m,m+2$. It can reserve unused labels on easier reports. Its input is the old report plus an update from someone who kept the actual evidence.

### A family reaching the bound

Here is one old pair of reports with exactly that many refinements. A and B are distinct. “All” means every person supplies that turn.

| Turn | Support |
|---|---|
| 1–1, 2–3, 3–4 | All |
| 2–2, 4–4 | A alone |
| 1–2, 3–3 | B alone |
| 1–3 | All or one person other than B |
| 2–4 | All or one person other than A |
| 1–4 | Any of the $m+2$ responses |

Every variable turn contains at least two of the always-backed shorter turns. The Local report cannot see any of the choices.

For Clock, the direct 1–3 always counts if B is excluded. Otherwise two disjoint shorter routes can replace it. The analogous statement for 2–4 uses A. The direct 1–4 is always replaceable by two routes sharing no turn name. The following lists specify turns in increasing link order. A return follows them backwards.

| Global exclusion | First route | Second route |
|---|---|---|
| A | 1–1, 2–4 | 1–2, 3–4 |
| B | 1–1, 2–2, 3–4 | 1–3, 4–4 |
| Anyone else or nobody | 1–1, 2–3, 4–4 | 1–2, 3–4 |

Thus ignoring one interval cannot reveal 1–4, and all Clock views remain the same.

For Joint the three long responses are all exposed. On 1–3 exclude B on 1–2 and 3–3, then ignore 1–1. Every indirect path has lost its first step. On 2–4 exclude A on 2–2 and ignore 2–3. On 1–4 exclude B on 1–2 and A on 4–4, then ignore 1–1. The only remaining possible first step of a replacement would use 1–3, which cannot reach the end without 4–4. In each case the direct turn’s local choice is still free. The corresponding pressure jump reads it in isolation.

All $m^2(m+2)$ combinations therefore occur in a single joint group of old reports. The executable family checks every label for rosters of two through eight.

## Enumeration and interpretation

For three names, [Rust](joint.rs) enumerates all $5^{10}$ local response tables before feasibility filtering. A table without an always-backed turn must use every name. An always-backed turn can be supplied by everyone. This leaves 9,591,549 feasible raw response tables. Canonicalize by retaining those whose permanent sets are already closed under the return-path rule. This gives 9,527,089 distinct Joint answers. Compute the older answers from each representative and group the Joint answers by each old label. Exact counts agree with the independent Python family on a largest group.

The two separate families considered together have 7,238,707 patterns, hence a 23-bit fresh label. The Joint family needs 24 bits. The increase of one bit is possible when repacking from scratch. The earlier 23-bit partition is uneven, so an unchanged old label needs room for 45 refinements in its hardest group.

## Long-chain lower bound

On $n\ge4$ links let A supply each singleton. Let everyone supply every two-link turn. Assign each three- or four-link turn a sole supplier other than A. All longer turns may be absent or have any single supplier. The Local report loses all choices on turns of length at least three because each contains at least two always-backed turns.

On a global exclusion other than A, singleton and two-link turns supply two disjoint replacements for every longer turn. For an odd length, put the singleton at opposite ends of two strings of size-two steps. For an even length use all twos versus one, then twos, then one. When A is excluded, the three- and four-link turns are present. Lengths at least five still have two disjoint routes, now with threes in place of ones. Clock therefore also gives a fixed report.

In the Joint family the only permanent turns are the two-link turns. They give at most one path between any two endpoints. One named withdrawal can break it if needed. Every other response is visible. Thus a common old pair of reports can hide at least
$$
 (m-1)^{2n-5}(m+1)^{(n-3)(n-4)/2}
$$
refinements. At $n=137,m=3$ this is $2^{18091}$. The arithmetic and individual coordinate controls are separate from the general construction. The precise long-chain maximum remains open.
