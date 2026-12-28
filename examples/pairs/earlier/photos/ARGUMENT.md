# What a photograph must leave possible

[Experiment](index.html) · [Proof map](MAP.md) · [Numerical checks](CARD.md)

## Human notes

28 December 2026 · Room A on Dust for Chris Pang. These results use the original [two-photo](origin/TwoCovers.txt) and [many-photo](origin/ThreeCovers.txt) models by Christopher D. Pang and Hearthline. The extra clue here rules out a bounded number of locations, with no new assumptions on the likelihood of the others.

### 1. Keep the location and the announcement fixed

Number m signs from 0. Sign j joins stalls j and j+1. A line has m+1 stalls. For odd m the same description gives a ring, with the last stall repeating the first. All sales are zero or one. All adjacent totals are one except the corrected sign. The corrected total 2s is public, with s either zero or one.

If sign j is the fault, the two adjacent sales both equal s. All other adjacent sales alternate. This determines the whole ledger. At stall i the sale is the parity of

    s + j + i + [i > j],

where the bracket is one when true. Each distinct possible location gives a distinct ledger. We use exactly the locations hidden in every observed photograph. An empty intersection is inconsistent.

The original #168 test says the ledger is known exactly when that intersection is a singleton. Every stall remains open exactly when the intersection contains three increasing signs with two odd gaps. The original #169 study asks for a singleton after all d visits and every stall open after every proper subset. We extend the latter test.

### 2. Two kinds of promise

Write a for the actual location, P for the candidates in an incomplete view and h≥1 for one more than the number of exclusions allowed. We assume a belongs to P.

**Protect a fixed actual case.** A truthful exclusion must leave a. At any stall, its actual value is therefore safe. At least h different locations in P must give the opposite value. Fewer could all be eliminated. With h or more, some opposing witness survives. A stall’s opposing witnesses may be quite different from another stall’s.

**Protect every possible case.** Require the fixed-case promise with each element of P in turn as the possible actual fault. This is equivalent to demanding at least h locations for each of the two values at every stall. If both values have h witnesses, any h−1 exclusions leave both values. For the converse, even the fixed-case test at a requires h rivals. Thus h−1 exclusions cannot remove all of P. Take one survivor as the protected actual case. Applying that promise leaves both values. The formal proof checks both directions.

In each experiment all photographs together must first leave just a. Testing single omissions suffices. Each smaller collection of photos is contained in a single-omission collection. It restores candidates, so any witnesses available after an exclusion on the smaller set of candidates remain available on the larger one.

### 3. Where the guarantees separate

Seven signs, correction zero, actual location 0. Let P = {0,1,3,4,6}. At every stall at least two rival locations disagree with the actual value. At stall 4 only location 0 gives a sale of one.

- If 0 really is the fault, a truthful clue cannot rule it out. One excluded rival leaves both values everywhere.
- If the promise applies to every still possible fault, consider 1 instead. Sign 0 could then be ruled out, leaving only zero sales possible at stall 4.

The example is checked in the two proof systems. The [editor](index.html#desk) embeds this same partial view in a larger album where all photographs together identify 0.

### 4. The sharp price

Suppose d≥1 photos are available and every photo may hide at most b signs. The two guarantees have the same exact feasibility conditions

    m ≥ 2hd + 1
    b ≥ 2h(d−1) + 1.

For necessity it is enough to assume the fixed-case test. Look at the two stalls beside a. In the real ledger these sales agree. In every rival ledger they differ. A rival disagrees with the real ledger at exactly one of the two stalls. Consequently h opponents for each one require at least 2h different rival locations after omitting one photograph.

A rival returned by omitting photo i fails exactly that photo. If it passed i too, it would have survived the full album. If it failed any other photo, removing just i could not restore it. Thus the d sets of returning rivals are disjoint. Count them together with a for the first bound. A photo must hide a and all the sets belonging to the other d−1 omissions, which gives the second.

For sufficiency put the fault at sign zero. Reserve the next 2hd signs in successive blocks of length 2h. Photo i hides zero and all blocks except its own. Signs outside this region remain visible. Every rival fails one photo and the full intersection is exactly zero. When d≥2, dropping a photo brings back exactly its block. For d=1 no photos remain, so all signs are candidates, including that block.

Each restored block consists of neighboring pairs 1–2, 3–4 and so on. For an odd stall index, exactly one member of each such pair disagrees with the actual sale. At a positive even stall, the count of opposing witnesses is the preceding odd count or one more. At stall zero it is h as well. Along with the true fault this gives h or h+1 opponents out of 2h+1 candidates. Both values have at least h witnesses. Additional possible locations cannot hurt. This proves sufficiency even for the stronger promise.

Setting h=1 gives the original thresholds m≥2d+1 and b≥2d−1. The formal comparison also recovers the original per-album criterion.

### 5. Why minimum-size designs must use neighboring pairs

Take exactly m=2hd+1 and put the actual fault at zero. On the odd ring this fixes the origin at the actual sign. The paired rigidity proof is stated at this origin. For a line it concerns the endpoint fault 0.

There is no spare location. Every returning set has exactly 2h rivals, and every location except zero belongs to exactly one set. Otherwise the first lower bound would be strict. Count the rivals that disagree with the actual sale at any odd-numbered stall. Across the entire ring there are exactly hd of them, one per pair. Each of the d returning sets needs at least h, so each has exactly h at this stall.

Now take three successive stalls with odd, even and odd index. The first step adds one opponent exactly when the corresponding odd sign belongs to the returning set. The second removes one exactly when the next even sign belongs. Both endpoint counts equal h. Therefore both signs belong or neither belongs. This holds for every pair in every returning set. Since a rival returns exactly when the unique photo excluding it is dropped, the same pairing holds in each photo. Its width is forced to be m−2h.

Conversely, a sole location at zero with each returning view made of zero and h such pairs gives the stronger promise by the count above. This proves that the two promises agree at the minimum even though they can disagree away from it.

### 6. Counting the smallest albums · written consequence

At a fixed actual sign there are hd labeled neighboring pairs. Partition them among d labeled omissions, h pairs each. Every resulting choice gives exactly one ordered album. The count is

    (hd)! / (h!)^d.

On an odd ring every sign may be used as the origin. The complete intersection identifies that origin, so these families do not overlap. Multiply by m for all possible faults. For three photos and no extra clue this gives 7 × 6 = 42 albums. For two photos surviving one more exclusion it gives 9 × 6 = 54. The [photo comparison](CARD.md) checks the masks of the designs as well as their counts.

## Unresolved

The factorial count and rotation step are written consequences, with finite checks. The general location and width prices, the two interpretations and the pairing criterion at zero have formal proofs. The probabilities of the remaining sales are a separate question from whether both values are possible.
