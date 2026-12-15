# Spend the unused deletion

[Workshop](../index.html) · [Run the count](check.py) · [Lean arithmetic and detours](Routes.lean) · [A different kind of shared observation](../spectral/README.md)

**Three people keep a log of connections. What can a new question reveal after the old report looked complete?** This example grew from Room B's clock experiment in the Hearthline workshop. Distinguishability is about a specified family of questions. The model here is a finite graph.

## The smallest picture to keep in mind

A start connects to a finish through three intermediate ticks. Alice supplies both legs of the first path, Ben both of the second, Cara both of the third. A separate direct connection may also exist.

- If the same person sits out the whole time, at least two detours remain. Erase any single edge and there is still a path. The direct connection is invisible to that question.
- Sit Alice out during the first legs, Ben at the finish, and erase Cara's last leg. Only the direct connection can work. At the finish Ben is excluded, so this reads whether someone other than Ben supplied it.

| Direct connection | Ben out at finish | Cara out | Alice out |
|---|---|---|---|
| Absent | No | No | No |
| Alice only | Yes | Yes | No |
| Ben only | No | Yes | Yes |
| Cara only | Yes | No | Yes |
| At least two suppliers | Yes | Yes | Yes |

A single change of eligibility and one deletion suffice for each column. Each question starts afresh. All five histories looked the same under the old questions.

## The question we count

There are N ordered ticks. Each edge goes from a smaller tick to a larger one. Each of three people supplies a nonempty list of edges. Lists can overlap. At each destination one person or nobody sits out for every edge ending there. An edge works if at least one supplier remains. In addition a query may erase one named edge for everyone.

The old report gives reachability for every pair of ticks, every such erasure and every **constant** exclusion. The new report allows **one change** of exclusion anywhere in each query. The price is the number of extra fixed-width bits needed in the worst case, given the old report and a shared decoder. Equivalently take the largest number of different new answer tables behind any one old table and round its base-two logarithm up. This counts information, leaving the cost of acquiring or computing the answers separate.

For 137 links (138 ticks) the price lies between **12,122 and 21,216 bits**. Room B's earlier construction gave 11,516 and the elementary upper bound was 21,316. The old construction separated the new answers without erasing anything. Spending the deletion lets three intermediate ticks do the work of six.

## Lower bound

Use u early ticks, t peers, the three hubs A, B, C, then r terminals. Here u,t ≥ 2 and r ≥ 1. Number ticks from zero.

1. Alice supplies all steps of length one and two among early ticks. Each longer edge among them is independently absent or hers. Each of the last two early ticks has her edge to every peer. Each earlier tick has the same binary choice to every peer. There are no edges among peers.
2. From every early tick and peer there is a Ben edge to B and a Cara edge to C. Alice supplies all peer edges to A. Every early tick has an independent binary choice of an Alice edge to A.
3. Each hub sends its own supplier's edge to every terminal. Each early tick to terminal edge has four choices (absent, Ben, Cara, shared), each peer to terminal edge all five. There are no other edges.

**Every old report agrees.** With Alice present, each optional internal Alice edge has two edge-disjoint fixed replacements. Between early ticks split the intermediate ticks by parity of their distance from the start, using one path per parity. A peer can serve as the next tick after the early block. For an edge to A, first reach two distinct peers. From either of the last two early ticks there are two direct peer edges. From any earlier tick take disjoint paths to a virtual next tick as above, replacing the two last destinations by different peers. Continue to A.

Every peer has the three fixed detours to each terminal. An early source has two fixed detours through B and C with Alice out. With Ben or Cara out use the other and any fixed path through A. Nobody out works as well. One erased edge cannot break both. This replaces each live optional edge after the same loss, so even paths using several optional edges carry no extra old information.

**Every choice is readable.** To test an internal Alice edge, exclude Alice until just before its destination and Ben thereafter. No other first leg can lead back to that destination. For a terminal query exclude Alice through the hubs and switch to Ben or Cara. Erase the remaining third hub's last edge. No earlier Alice leg survives and no terminal has an outgoing edge. Those two answers distinguish all four early choices. Peers also permit the third query, Ben out first, then Alice, erasing Cara's last edge. Peers have no later peer edges that could interfere.

At u = 73, t = 15 and r = 47 this gives

| Independent positions | Count | Choices |
|---|---:|---:|
| Internal, including edges to A | 71·70/2 + 71·15 + 73 = 3,623 | 2 |
| Early to terminal | 73·47 = 3,431 | 4 |
| Peer to terminal | 15·47 = 705 | 5 |

The product is strictly above 2^12121 and at most 2^12122. This is the best split in the displayed family. At 11 ticks the split (3,2,3) gives 131,072,000,000 distinguishable logs. Room B's 640-log example on 11 ticks used a different allocation and needed no deletion while reading.

## Upper bound

A gap-one edge's five possible states are visible under constant exclusions. For gap two, erase one leg of its only detour to learn the direct responses. Longer paths cannot leave the span and return.

For a gap of three, consider the two length-two detours. If all four legs are shared, both detours always work before erasure. The long edge can be omitted, even in a larger path. Otherwise choose a constant exclusion that disables a non-shared leg. If it leaves the start, erase the other possible first leg. If it enters the finish, erase the other possible last leg. This also cuts the three-step detour. Thus the old report determines at least one direct response. A fixed yes leaves at most three symbols and a fixed no at most two. The receiver knows how to choose the test from the shorter edges.

There are 135 gaps of length three and 9,045 longer edges. A mixed-radix index therefore needs at most the rounded-up log of 3^135 · 5^9045, or 21,216 bits. Replacing any omitted edge by its always-available detour works under the same schedule and deletion, even when several replacements are used.

## Replay and scope

From the repository root run

```sh
python3 -B examples/detours/check.py
lean examples/detours/Routes.lean
```

Python traverses all 1,600 smallest-family logs and all 15,625 four-tick assignments. At 138 ticks it compares the minimal and maximal possible active graphs in 1,519 constant tests, and rules out alternative paths for all 12,600 isolating answers even in the maximal graph. These are extremal checks over the entire family. It never enumerates 2^12122 logs. Lean checks the three detours, the five direct responses and the two integer bit lengths. The construction and the global counting bounds above are hand proofs. The exact 137-link price remains open.
