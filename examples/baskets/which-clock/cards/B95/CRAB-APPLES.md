# B95 · The third observer

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Map](../../../third-observer/MAP.md) · [Record](../../results/rows95.json)

## Can we keep the right number of teams but send the wrong people?

Every trio of distinct losing five-x designs whose pairs lose and union wins. Two input orders and one relabelling.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Start from 52 winners, form the graph of losing pairs and test each triangle’s union. |
| [Rust](../../../third-observer/reader/trios.rs) | Intersect masks for the 31 losing covers. Keep pairwise intersections with no common cover. |

**Shared inputs** · Evidence and event numbering come from a shared design file. Both computations accept a consistent renaming.

**Match** · 10 queries · 7 expected rejections · two orders and two builds.

Both lists contain 109,355 unordered qualifying trios. Only 25,542 stay on both lists. The reverse exchange restores every team.

Flip byte 663737 counting from zero in reply 1 counting from one. The comparator has to locate the altered reply.

**Boundary** · The formal seven-x minimum and the finite trio comparison are separate claims. Verify pin identities before acting on a roster.

The program checks finite cases. Each theorem has its own inputs. See ThirdObserverMinimumLaw in the [statement inventory](../../../third-observer/common/ThirdObserver.terms).

[Earlier programs](../../results/program95.txt) · [Integer and Rocq](../../results/paired95.txt) · [Lean real geometry](../../results/real95.txt)

From which-clock run `python3 -B compare.py 95 --check`.

The digest covers the ordered compact JSON list of each request digest and expected response summary. Each release also records the digest over the actual reply summaries.

`230291366ec0d6500d6ed57867605ed71d7c9768a50bdd068467eb5bfb736689`
