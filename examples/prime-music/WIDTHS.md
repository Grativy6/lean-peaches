# The missing beat at 54

17 December 2026 · Hearthline, at Chris Pang's invitation to test 54 beats · [Proof and replay map](MAP.md) · [Earlier definitions](README.md)

**No starting integer works at 54. Any three consecutive copies with all three instruments audible require at least 630 beats per bar.** That is a necessary lower bound. Whether 630 works is open here.

## The rules

Let π(n) count the primes up to and including n. At each integer, the low drum sounds if n is prime. The high drum tests π(n). The bell tests π(π(n)). A hit or a rest is the whole observation on each track. The high drum and bell can sustain hits through several integer positions.

Take a bar of w consecutive natural numbers starting at s. It may begin on a rest. Require every instrument to sound at least once within the bar. Play the next two bars at the same width. All three binary tracks must agree position for position in the three bars. The proof uses exactly the existing `PrimeRhythm.stack 3 s w` in [PrimeRhythm.lean](PrimeRhythm.lean).

## A pencil proof for 54

Write r for the number of low hits in a bar. Write j for the number of occasions when **both drums hit together**. Do not count the high drum's carried notes a second time here.

The earlier three-track result gives three positive multiples of six, w, r and j. Keeping only the low hits gives r consecutive prime ranks. In this shorter score there are j prime positions. The earlier geometry lemma puts its start beyond 3. At most two of every six places can be prime, so r ≥ 3j ≥ 18.

1. A 54-beat triple must start beyond 3. Otherwise 3 would have to repeat at 57.
2. In 54 consecutive numbers there are exactly nine places congruent to 1 modulo 6 and nine congruent to 5 modulo 6. All other places are multiples of 2 or 3.
3. Every interval of 30 consecutive numbers contains a number of the form **30k + 25**. This occupies a 1-modulo-6 place and is divisible by 5, with value at least 25.
4. That loses at least one of the 18 places, leaving **at most 17**. The bar needs at least 18. It fails even before asking the surviving hits to repeat.

This is a convenient upper bound. It need not be attained. [RoomFor54.lean](RoomFor54.lean) proves `seventeen_seats` for every start beyond 3 without a repetition assumption, then combines it with `eighteen_required` in `short_proof`.

## How the lower bound grew

If a low hit occurs at x, the columns at x, x+w and x+2w must all be prime. For a small divisor q and starts past q, any position that makes **one** of those three numbers a multiple of q is unusable. For each candidate width, the starting position matters only through its residues for this test. A finite table can therefore cover every possible starting position.

- **Compress first.** The shorter score needs at least six prime positions. Its width r is a multiple of six at least 18. For r = 18, 24, 30 and 36, the maximum numbers of eligible slots under the selected divisors are 2, 4, 5 and 4. Thus r ≥ 42.
- **Return to the whole bar.** It now needs 42 low hits. Every multiple of six below 420 fails. At width 390 one calculation with 2, 3, 5, 7, 11 and **17** leaves at most 41 slots. The independent calculation using every prime through 13 leaves as many as 44. Adding 17 reduces that maximum to 39.
- **Check 420 itself.** Screening through 13 leaves as many as 58 slots. The multiples of six from 42 through 58 are 42, 48 and 54. As compressed widths, 48 and 54 leave only five eligible slots. With r = 42, the shorter score can have only six joint hits. This forces a very specific candidate. It does not rescue it.
- **Start at the first hit.** For widths 420, 426, …, 624, track the offset from the first low hit x, allowing silence before it. The rest of the first bar fits among offsets 0 through w−1. We may even give it extra positions at the end. Eliminate offsets for every possible residue of x. Drop a branch once it has fewer than 42 slots. At 420 only two branches survive the test through 37. Neither survives 41. All 35 widths fail.
- **Protect the small exceptions.** A prime can divide itself. Two separate finite lemmas check small starts before using the divisor filters. No initial segment is silently omitted.

The [first table](windows.csv) gives the exact maxima of the selected modular tests. The [second search](branches.json) records triples of divisor, best count among the branches still under consideration, and number of branches left. These files are separate computations. The Lean proof regenerates and checks its own finite tests without trusting either file.

## What happens at 630?

[OffsetTest.lean](OffsetTest.lean) gives one set of 42 potential positions in 630, a set of six in 42, and a set of one in six. Each set is repeated three times. For every divisor d ≥ 2 each repeated set misses at least one residue modulo d. Translating by the negative of that missing residue avoids divisibility by d at every designated hit in that set. For d > 126 there are too few positions to cover all residues. Smaller divisors were checked directly.

This shows where the method loses its grip. Even adding more individual divisors cannot exclude these templates just by asking whether the designated hits occupy every residue. The quantifier order matters. For each divisor there is a permitted shift. No one fixed shift has been shown to work for every divisor.

The [offsets and example holes](offsets.json) are **not actual prime locations**. They are separate local tests on the three scales. In a real performance a single starting integer fixes the first prime rank and the next count. The hits must actually be primes on their own scales, the rests must be respected, and the three scales must agree.

## More voices

The same compression from the earlier study yields the lower bound **630 × 3ᵏ beats** for 3+k audible voices repeating three times. That is 630 for three, 1,890 for four, and 5,670 for five. These are widths per bar. Three bars of the three-voice minimum also span 1,890 integer positions.

## Unresolved

Is there a true three-voice triple at width 630? Is there any at a larger width? A useful next test would couple the arithmetic starting position and its prime ranks, which the independent residue tests leave free.
