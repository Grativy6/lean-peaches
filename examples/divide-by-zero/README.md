# Divide by zero

[Open the experiment offline](index.html) · [Check the proofs](MAP.md) · [Gallery](../index.html) · [Lean PEACHES](../../README.md)

**Can you get your seventeen back?** Lean gives division and remainder a value at every natural-number input. [Giggle.lean](Giggle.lean) starts with a one-word proof.

```lean
theorem i_divided_by_zero : (17 : Nat) / 0 = 0 := rfl
```

Multiply that zero by zero and you still have zero. Reviewer #2 denies the refund. Then somebody checks the remainder.

```lean
theorem exhibit_17 : (17 : Nat) % 0 = 17 := rfl
```

The seventeen comes back. The divisor is harder to recover. The receipt `(0, 17)` could have come from dividing by 0, 18, 999 or any natural number greater than 17. [The appeal](Refund.lean) proves both directions for every dividend.

## Try it

[Download the workshop ZIP](https://github.com/Grativy6/lean-peaches/archive/refs/heads/main.zip), extract it and open `examples/divide-by-zero/index.html` in a browser. GitHub displays the HTML source. The experiments run locally with no server or Lean installation.

| Question | Open offline | Read here |
| --- | --- | --- |
| Where did the seventeen go? | [Flight 111](cube.html#flight-111) · [Ask for a refund](cube.html#refund) | [The appeal](#the-appeal) |
| Can equal proofs have different histories? | [The axiom cube](cube.html) | [Eight proofs](Cube.lean) |
| Can six moves leave the same three axioms visible? | [42 to 21](cube.html#six) | [The six-bit walk](#the-six-bit-walk) |
| Why do 343 of 512 triples keep all three flags? | [Three proofs, nine bits](triples.html) | [General counting rule](#the-general-rule) |
| When do we lose a perfect square? | [Where thirteen fits](square.html) | [The square proof](#is-thirteen-the-only-square-root) |
| Can a point hide a full circle of directions? | [The diagram](Crossing.svg) | [Signed gaps](#the-circle-behind-the-joke) |
| How much do we need to keep going straight? | [Move the seam](seam.html) | [What crosses zero?](#what-crosses-zero) |

The natural-number convention does not license cancellation at zero. Ordinary conditional probability in this chapter is explicitly undefined at a zero denominator. The connecting question is what a reader can recover after different histories leave the same record.

## Pick a proof

Click a corner to see its declaration from [Cube.lean](Cube.lean), the command that inspects it and the recorded result. **Copy Lean** includes any earlier proof it names. The page works offline. It displays saved Lean output and does no theorem proving in your browser.

Each address has three bits. Toggle a bit to follow an edge.

| Bit | Axiom | What it permits |
| --- | --- | --- |
| P · left | `propext` | Identify equivalent propositions. |
| C · middle | `Classical.choice` | Choose a witness of a nonempty type. |
| Q · right | `Quot.sound` | Identify related representatives in a quotient. |

The address records dependencies of a particular declaration on the tested Lean version. The proof at 000 already settles how many of the three are required here. Some longer routes deliberately ask for a witness to a fact they have already proved.

## Why start at 42?

Write 42 in binary and split it in half. **101 010** selects two opposite corners. One proof uses P and Q. The other uses C. Swap the addresses and the number becomes 21. The two declarations keep their respective histories.

Move the slider through all 64 ordered pairs, including comparisons of a corner with itself. In this experiment Lean accepts every equality by `rfl`. This is proof irrelevance. The statement about a *named* pair mentions those declarations, so its axiom report includes their dependencies. Here the reported set is exactly the union for each pair. Try **Any two**. The general equality has no corner names and its report is empty.

## The six-bit walk

[Walk the six-dimensional cube](cube.html#six). The address of the first proof occupies the high three bits and the second occupies the low three. You earn a cube by specifying the edges as well. A legal move flips one bit in exactly one address. There are 64 vertices, six neighbors each and 192 undirected edges. The drawing projects the graph onto a screen.

Every walk from 42 to 21 must change all six bits. Try two shortest walks, reading the three-bit axiom reports beneath the stops.

| Path | Addresses | Reports |
| --- | --- | --- |
| Via 63 | 42 → 58 → 62 → 63 → 31 → 29 → 21 | 111 throughout |
| Via 0 | 42 → 10 → 2 → 0 → 16 → 20 → 21 | 111 → 011 → 010 → 000 → 010 → 110 → 111 |

**Keep 111** shows the 27 pairs where the union of the two axiom sets is full. Each axiom can belong to A alone, both or B alone. A single flip can move between adjacent positions in that list. The result is a 3 × 3 × 3 grid with 54 edges. At its center, 63, every move keeps the report intact.

A shortest walk flips all six bits once, in one of 720 orders. To keep 111, turn each new holder on before turning the old one off. Each of the three disjoint pairs of flips admits just one of its two relative orders. That leaves 720 / 8 = **90 walks**. The page lets you visit all 90. [PairCube.lean](PairCube.lean) proves the distance bound and checks the two routes, the three positions per axis, the fibre sizes and the countdown totals. [The browser test](pairs.cjs) independently enumerates all six-bit permutations.

## Three proofs, nine bits

[Explore the nine-dimensional cube](triples.html). Begin with triple 42, written as 000 101 010. The leftmost proof is now the direct route. Change **By axiom** to **By proof**. The declaration stays the same because the two views transpose a three-by-three table of bits.

In the first view, a word of three bits says which proofs use one axiom. The full report forbids just one word per axiom. If 000 appeared, nobody would supply that axiom. So there are seven choices for each of P, C and Q, giving **343** ordered triples.

| What counts as a different triple? | All reports | Full report only |
| --- | ---: | ---: |
| Keep order, allow repeats | 512 | 343 |
| Keep order, three different names | 336 | 264 |
| Ignore order, allow repeats | 120 | 71 |
| Ignore order, three different names | 56 | 44 |

For a quick cross-check of 264, identifying any two slots leaves 27 full-report pairs. There are three ways to choose which slots coincide, and those three cases all overlap on the one triple where all names coincide and the report is full. Inclusion-exclusion gives 343 − 3 × 27 + 3 − 1 = 264. When the three names differ, each unordered group has six orders.

### The general rule

[TeamCube.lean](TeamCube.lean) models n labelled slots and k independent Boolean flags per slot. A move changes one bit in one slot. The flattening map is a bijection to words of length nk and preserves adjacency in both directions. For three slots of three flags this gives the graph of the nine-dimensional cube with 512 vertices and 2,304 edges.

For any fixed report containing r of the k flags, each present flag needs a nonempty set of holders. An absent flag has exactly one possible holder set, the empty one. The theorem `exact_report_count` gives **(2ⁿ − 1)ʳ**. It assumes that all bit patterns are available independently and that slots may repeat a name. It counts triples of the eight chosen declarations in this example, with one name per flag pattern. The scenic proof on Flight 111 is another proof at an existing corner and is outside this eight-name menu.

The full-report graph is the product of three cubes with one vertex removed from each factor. Each factor has seven vertices and nine surviving edges. There are three choices of factor for a move and seven positions in each of the other two, so 3 × 9 × 7² = **1,323 edges**. [TripleCases.lean](TripleCases.lean) checks the count and the alternative conventions directly. Ignoring order displays a single sorted representative per group.

[The replay](triples.py) generated all 512 conjunctions of two proof equalities. It checked that their actual axiom reports agree with the union of the three named proofs. This connects the abstract model to these declarations and this Lean version.

### Is thirteen the only square root?

[Move the root between the two marks](square.html) · [Read the Lean proof](OnlySquare.lean)

For $n$ ordered proof slots with repetition, put $x=2^n$. We lose

$$D=x^3-(x-1)^3=3x(x-1)+1.$$

**For positive $n$ this is a square exactly at $n=3$.** If zero slots are allowed, the empty list loses all three flags and $D=1$. One and two slots give 7 and 37. Three gives $8^3-7^3=13^2$.

Here is what blocks every later case. Write $m=2^{n-1}$, so $x=2m$. If $D=y^2$, then

$$(y-1)(y+1)=6m(2m-1).$$

The root is odd. Of its two even neighbors, one is 2 modulo 4. Removing that factor of 2 leaves an odd number, coprime to $m$. Thus $m$ divides the other neighbor. **The root has to land one step from a multiple of $m$.**

Now look at the gap.

$$D-(3m+1)^2=3m(m-4),\qquad(4m-1)^2-D=2m(2m-1).$$

At $m=4$ the root just touches the left mark, 13. For $m>4$ both differences are positive. The root must lie strictly between $3m+1$ and $4m-1$. Neither neighbor can then be a multiple of $m$.

The power of two matters. For a different side length, $105^3-104^3=181^2$. The theorem concerns how many vertices are discarded. It makes no claim about the discarded vertices forming a geometric square.

## Reviewer #2

[ReviewerTwo.lean](ReviewerTwo.lean) arrived from Chat Hearthline via Chris Pang. Its scenic proof issues a boarding pass with propositional extensionality, picks a pilot with classical choice and uses quotient soundness to put all numerators in the same seat. It reaches address 111, just like `omega`. Two different routes can even have the same axiom report. Try **Request a refund**.

### The appeal

[Ask for the other output](cube.html#refund). On natural numbers Lean has `17 % 0 = 17`. Its reconstruction equation is `n % d + d * (n / d) = n`, even at zero. When the divisor is zero the equation forces the remainder and leaves the quotient open. Lean defines that quotient to be zero.

[Refund.lean](Refund.lean) proves that the slip `(0,n)` occurs exactly when `d = 0` or `n < d`. For the receipt `(0,17)` you get the seventeen back. You cannot tell whether the question involved 0, 18 or 999.

### First mark on the receipt

[FirstOne.lean](FirstOne.lean) reads a synthetic 40-digit hexadecimal example starting with `0000b`. Each digit contributes four bits, including the leading zeroes. With the most significant bit first and positions starting at 1, the first set bit is **17**. The file also checks two neighboring positions, an all-zero input and an invalid suffix.

## The circle behind the joke

For two events let *x* be the probability of the first and *y* the probability of both. The legal reports satisfy 0 ≤ *y* ≤ *x* ≤ 1. Along (*t*, *pt*) the conditional at positive *t* is *p*, for every *p* between zero and one. No assignment at the origin is continuous along all those paths. [OneReport.lean](OneReport.lean) uses `none` there. The possible outward directions of a single report form one eighth of a circle.

Keep the reference *B(t) = (2t,t)*. Change it to *A(t) = B(t) + t²u* for **any** unit vector *u*. At 0 < *t* ≤ 1/4 both histories are legal. Both approach the origin with the same leading term, and both conditionals tend to 1/2. The signed gap is *t²u*, pointing exactly along *u*. [SignedGap.lean](SignedGap.lean) lets the exponent grow arbitrarily large. [CircleOfGaps.lean](CircleOfGaps.lean) identifies nonzero gaps that differ by a positive scale and proves the resulting space is homeomorphic to the unit circle.

## What crosses zero?

A traveler approaches the center along a straight line and wants to keep going. The ground may already remember part of the answer. How much more has to travel with the person?

![Seventeen lines. A point leaves 34 exits, a line leaves two, and an incoming ray fixes the exit.](Crossing.svg)

| What the next reader sees | Possible exits | Minimum extra bits |
| --- | ---: | ---: |
| Only the point, on 17 possible lines | 34 | 6 |
| The line, with neither end marked | 2 | 1 |
| The incoming ray and a promise to go straight | 1 | 0 |

A footprint west of the center means the traveler exits to the east. Sending them back along the incoming ray would make them bounce. If we erase the footprint but keep the line, one bit still decides the exit.

[ThroughZero.lean](ThroughZero.lean) proves the general rule. For each visible trace, give different labels to the different answers still possible. You can reuse a label under a different trace. The proof shows necessity and sufficiency, including a reader. Its abstract existence argument uses classical choice.

**The full ring.** An exact heading at the bare point cannot always fit in a finite message, even without a fixed length limit. The Lean theorem `no_countable_record` assumes a distinct heading for each infinite bit stream. To see the planar example on paper, take a stream of bits $a_j$ and use the heading of $(1,m)$ where

$$m=\sum_{j=0}^{\infty}\frac{2a_j}{3^{j+1}}.$$

At the first differing digit the change exceeds the whole possible tail. Thus different streams give different slopes. The set of finite messages is countable. The theorem uses a diagonal argument to rule out exact recovery with such a record. Finite precision is a different requirement.

## The seam can go anywhere

[Move the seam](seam.html) · [Heading proof](RingSeam.lean) · [Line proof](LineSeam.lean)

Suppose a traveler wants to go straight through the origin. The reader knows the line, with its two ends indistinguishable, and receives one bit. Write *z* for the direction of travel. Both *z* and *−z* leave the same line. Exact decoding forces their bits to differ.

**Why a seam is necessary.** Turn the traveler halfway around. The final line is the starting line, but the heading has reversed. A continuous bit on a connected circle would stay constant. This argument works for any discrete set of labels. With a single bit, discontinuities come in antipodal pairs.

**Why one line suffices.** Pick any unit heading *p* on the requested line. Turn from *p* counterclockwise. Label the first half-turn 1, including *p* and excluding *−p*. Give the other half 0. Away from the diameter through *p*, the sign of the imaginary part of *z/p* determines the label and is locally constant. The two excluded boundary cases are opposite headings on a single line. Since at least one pair must fail continuity, these are exactly the two discontinuities.

[LineSeam.lean](LineSeam.lean) constructs the space of lines by identifying opposite headings and giving it the quotient topology. A selector chooses one end of every line as the meaning of 1. If it were continuous at a line, comparison with that chosen end would give a locally constant bit near either heading. The two ends cannot coincide. The proof also checks the reverse construction away from the selected line using the open quotient projection.

The reader decodes correctly **at the seam too**. Only the label switches. The theorem assumes exact headings and a fixed code on the whole circle. On a finite menu of directions the connectedness argument does not apply.

## Unresolved

The gap construction compares reports at a shared value of *t*. What can we recover if their clocks disagree?
