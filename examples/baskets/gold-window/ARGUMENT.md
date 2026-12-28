# A dial and a missing radius

[Eight questions](README.md) · [Proofs and checks](MAP.md) · [Experiment](index.html)

## B102 · Which reading?

Turn by β = (3 − √5)/2 revolutions per step. There are six spokes, numbered 0 to 5. Put α = 6β = 9 − √45. The integer K is the nearest spoke number before reducing it modulo six. In spoke units the signed residual is D = αn − K. The display gives K modulo 6 and the nearest integer to MD for a positive integer M. Half ties go up.

An exact residual identifies n because two different n would make α rational. In an exact expression u + v√5 the second coefficient is −3n. The reader here receives an integer code instead. Let A(n) be the nearest integer to n√45. For nonnegative n the exact integer computation is

~~~text
A(n) = (1 + isqrt(180 n²)) div 2
K(n) = 9n − A(n)
R(n) = M A(n) − A(Mn)
~~~

An odd square cannot equal 180 n². The two strict half-integer comparisons are unambiguous. [The Lean bridge](Link.lean) proves the real formula and the integer reader agree for every natural step and scale. At M = 1,000 the codes of 3 and 4,184 are both −125 on spoke 1. The gap alone also repeats at 2 and 331. The four-place code at the later Fibonacci example is +3,167.

## B103 · How fine?

A larger M need not refine earlier bins. Scale 5 works for the first 24 positive steps. At 6, steps 2 and 23 merge. Define a block of length N by two indices with 0 ≤ i < j and j − i < N. Requiring separation for every such pair allows any nonnegative integer starting step.

| Length | Start at 1 | Movable start |
|---:|---|---|
| 17 | Exactly M ≥ 3 | Exactly M ≥ 5 |
| 377 | Exactly M ≥ 87 | Exactly M ≥ 87 |

For the movable 17 case, scales 3 and 4 fail on 5 / 18 and 8 / 21. For 377, just five pairs with difference 233 witness all 86 smaller scales. The upper bound uses a separation estimate independent of the starting step. It covers the drawn sunflower numbered 0 through 376.

Here is the integer estimate behind the proofs. Set T = 10¹², L = 2,291,796,067,500. Then L < Tα < L+1 by squaring. For h = j − i define δ(h,z) = Lh − 6Tz. Matching the two displayed fields forces, for some integer z,

~~~text
|M δ(h,z)| < T + M h.
~~~

The spokes force K(j) − K(i) = 6z. The gap codes force A(Mj) − A(Mi) = M(9h − 6z). Subtraction cancels the common start. Rounding can contribute less than one unit across the two ends together. The paired proof gets the same bound by sandwiching the floor square root at the difference between its two possible carry values.

If the residue of Lh modulo 6T is at distance at least b from either endpoint for every 0 < h < N, then M(b − N) ≥ T suffices. Checking h through 376 gives b = 11,516,272,500. Checking through 4,448 gives b = 641,782,500, so every integer M from 1,559 on separates even moving windows of length 4,449.

For the window **1 through 4,184**, 963 is the first passing scale. The proof carries a pair of clashing indices for every smaller scale. [Lower](lens/lean/Lower.lean) and [its Rocq counterpart](lens/rocq/Lower.v) check their ranges and values. The witnesses are packed as 8192i+j. The independent comparison table is checked against every one of the 962 pairs. For M ≥ 963, only differences 2,584 and 4,181 survive the initial estimate here. The exact square-root condition rules out 2,584, including the tight M = 963 case. The remaining difference leaves three possible starts. At 963 none collide. Scale 1,537 merges 1 with 4,182. Scales 1,538 through 1,558 pass the three-start test, and the bound above handles every higher scale. This gives 1,538 as the first permanent guarantee. These two prices are for the anchored window.

## B104 · Six ways around one point

A RAINBOW point a + bη has η = exp(iπ/3) and norm Q(a,b) = a² + ab + b². One turn through 60° sends (a,b) to (−b,a+b). It preserves Q. A nonzero point has six distinct rotations. Exactly one is in the sector a > 0, b ≥ 0. There, for fixed n and a, the second coordinate is determined by

~~~text
(2b + a)² = 4n − 3a².
~~~

Only 1 ≤ a ≤ floor(√n) need be examined. Solving for b and testing the original equation gives the ordered list of representatives. Six times its length is the population. Also Q = (a−b)² + 3ab. No norm is 2 modulo 3. This disposes of 17 and 4,184 immediately. Passing that test is insufficient. The full factor-count and divisor-sum controls are numerical comparisons against established arithmetic, as described in [Review 18](https://github.com/Grativy6/peer-review/blob/a8bc963f6cdd99b672b3c00b9e1db53e63c813e3/our-own-work/atlas.md).

## B105 · Retain the route

Multiplication takes (a,b) and (c,d) to (ac−bd, ad+bc+bd). Conjugation gives (a+b,−b). Check the product norm by expansion. A conjugate pair multiplies to (Q,0). For 7 use (2,1). For 13 use (3,1).

For 49 the two mixed-sign words meet at (7,0). The repetitions of one sign give (3,5) and the reflected representative (5,3). The signed-angle order in the picture gives 1, 2, 1. For 91 both orders of the factors give identical products, two routes per packet. Factor orders of identical primes are counted only once. These are path counts, with no law for combining amplitudes.

## B106 and B107 · A short exclusion list

At M = 1,000 through 20,736 the separation estimate leaves only six possible positive differences. To see how to find them without guessing, use the adjacent integer pairs (6,765, 2,584) and (10,946, 4,181), whose determinant is one. The coordinates of (h,z) are

~~~text
x = 4181h − 10946z
y = 6765z − 2584h
h = 6765x + 10946y
δ = 396637500x − 245145000y.
~~~

The bound |δ| < 1,000,020,736 puts both x and y between −1 and 2 inclusive. Checking those 16 pairs leaves h in {4,181, 6,765, 10,946, 13,530, 15,127, 17,711}. [Fence](lean/Fence.lean) and [Fence.v](rocq/Fence.v) verify the bound.

Through 4,449 only the first difference is possible. Test starts through 2, 150 or 267 to exclude every earlier value for B102, B106 or B107 respectively. The next start in each case provides a genuine witness. The 151 / 4,332 shells have 12 and 18 points. At 268 / 4,449 the two representative lists are (4,14), (14,4) and (37,40), (40,37). The counts agree while the directions differ.

## B108 · Recover directions, lose radii

For occupied shells, keep the set of directions with a common reference orientation. A pair of representatives has the same ray when ad = bc. Use both directions of containment. Even a single common ray forces indices of the form i = tr² and j = ts². Subtract the shorter vector from the longer until both agree. The first coordinates strictly decrease in sum. Reversing this descent expresses both as positive integer multiples of one common vector. Its norm is t.

For i < j < 20,736, put B = s+r and d = s−r. Then h = tBd, B ≤ 288 and 0 < d < B. Check only divisors B of h and divisors d of h/B for which B−d is even. Each gives one candidate i = (h/B/d)((B−d)/2)². The [six tests](lean/Sieve.lean) check the display and the whole direction set. For example, 3,844 and 10,609 share the horizontal axis and the same number of points but have different off-axis directions.

At 3,025 and 20,736 there is just one sector representative, respectively (55,0) and (144,0). Their complete normalized shells coincide. The displayed spoke is 3 and code −317. All earlier matches have been excluded.

The Rust reader uses floor(2ᵏ a/(a+b)) modulo 2ᵏ. At n ≤ 65,535, 3(a+b)² ≤ 4n gives a+b ≤ 295. Unequal rational coordinates differ by at least the reciprocal of the product of their denominators. Since 295² < 2¹⁷, 17 bits suffice, including the wrap at the horizontal ray. At 16 bits (51,205) and (52,209) both give 13,056 while their cross products differ by one. All coarser binary floors still agree. The [exact threshold](lens/lean/Rays.lean) concerns this code.

## B109 · A limit that survives every scale

If Q(a,b) is divisible by four, both coordinates are even. This follows by checking the four parities. Halve the coordinates repeatedly on shell 4ᵏ. At norm one only (1,0) lies in the reference sector. Conversely doubling it k times gives a witness. The powers therefore have exactly the same normalized directions, and they are distinct indices. Every fixed finite label list must repeat on this family, regardless of how it is calculated.

Another recurrence explains the concrete gaps. F₀ = 0, F₁ = 1. By induction Fₖ₊₂² − Fₖ² = F₂ₖ₊₂. At k = 10 the two radii are 55 and 144, with gap F₂₂ = 17,711 in the indices. At k = 11 we get 89 and 233, whose squares match at four places. The latter match is formally exhibited. Its firstness at that scale is a finite two-reader result.

## Unresolved

The proof identifies a Fibonacci gap and a separate family of inevitable repeats. It does not claim every first repeat must have Fibonacci radii, that radii can be hidden when size is measured, or that the selected joint model occurs in a living flower.
