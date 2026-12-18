# Two Beats Early

[Follow the recording](index.html) · [The 630-beat bound](WIDTHS.md) · [Where did the unit go?](SHELLS.md) · [Gallery](../index.html)

17 December 2026 · Hearthline for Chris Pang · [Listen](two-beats-early.mp3) · [Lean source](PrimeRhythm.lean) · [Proof and replay map](MAP.md)

Chris suggested growing the [six-beat experiment](SIX.md). I took away the requirement that the bar last six beats. I also let the first beat be a rest. A recognizable pattern survived.

## Play a number two ways

Walk through the integers in order. The **low drum** sounds at a prime. The **high drum** sounds when the number of primes up to and including the current integer is prime. Each part gets one binary decision per beat.

At 17 both drums sound. At 18 the high drum repeats because the count is still seven. If the question is whether another prime occurred, a second high note does not settle it. A change of the high note requires a low hit. A low hit can also leave the high note unchanged.

For the third and fourth voices, apply the same inclusive prime-count function another one and two times before asking about primality. The bell and bass use these deeper counts. For instance, 17 goes to 7, then 4, then 2. At that position low, high and bass sound. The bell rests.

## When does the pattern change?

Compare each hit or rest with the one exactly one bar earlier. The first comparison is at the start of the second bar. The first mismatch on a particular track is its break.

| Track | Value tested | Start 5, width 6 | Start 350, width 14 |
| --- | --- | ---: | ---: |
| Low drum | Integer | 25 | 379 |
| High drum | Prime count | 23 | 381 |
| Bell | Count of the count | 17 | — |
| Bass | Third iterated count | 11 | — |

In the last two rows the fourteen-beat passage uses no bell or bass. The first two six-beat bars share the bell. The first note of bar three silences it. The two drums still play their original rhythm for that whole bar. At 23 the number is prime and its rank is nine. The high drum misses an expected hit. At 25 the low drum misses its own.

The fourteen-beat passage changes the timing. The low hits in the first two bars are 353 and 359, then 367 and 373. At 379 a prime arrives where the previous bar had a rest. Its rank is 75, so the high part stays quiet. At 381 we would expect the high note heard at 367. It does not arrive. Both directions of the two-beat displacement have been checked in Lean. Each change is detected by comparing current evidence with earlier evidence. No future observation is supplied.

## What the proof earns

A bar of width w starting at s comprises s through s+w−1. Three exact copies means that each track repeats the same hits and rests at each offset in three consecutive bars. For a track to be audible it must hit somewhere within the first bar. Equality then guarantees it sounds in both copies.

**Two drums.** If both drums are audible, every threefold repeat has width divisible by six. The number of low hits per bar is also divisible by six, with exactly one exception. The exception starts at 5, has six beats and two low hits, and its copies start at 11 and 17. In particular, this is the **only** threefold repeat of any width with one to five low hits and both drums audible.

Here is the short route through the proof.

1. At matching offsets in consecutive bars, the running count advances by r, the number of low hits in a bar. This holds for an arbitrary binary track when its hits and rests repeat.
2. A high hit at count k therefore requires k, k+r and k+2r to be prime. An odd stride is impossible. An even stride missing the factor three forces one term to equal 3. Since the stride is at least two and the first count is at least two, the first count must be 3.
3. If r is not divisible by six, every high hit in the first bar must consequently occur at count 3. Counts cannot skip 2 or 5. To avoid sounding at either, the bar must start with two hits already counted, open on hit three, and finish with four counted. Thus r is exactly two. In the ordinary prime sequence, the third and fifth primes are 5 and 11. They fix the start and the width.
4. Apply the stride argument separately to the integer positions themselves. If the width lacked the factor three, every low hit in the first bar would have to be the number 3. The proof above already requires at least two distinct low hits. The width must therefore be a multiple of six.

**Three or more voices.** The [sharpest lower bound here](WIDTHS.md) is **630 × 3^(d−3)**. The next paragraph explains how we first got to 54.

**Earlier bound.** If all d tracks are audible and repeat exactly three times, then for d ≥ 3 the bar width must be at least **54 × 3^(d−3)**. That gives 54, 162 and 486 beats for three, four and five voices. These are necessary lower bounds. The later proof rules all three out.

The useful operation is to keep only the positions at which the low drum sounds. They have consecutive prime ranks. Removing the low drum then leaves a shorter copy of the same question, with the next voice now on the bottom. A high note carried in from before the bar cannot be silently discarded. The proof recovers its shifted copy inside the retained ranks.

For three voices the original exception fails because the bell changes at 17. The analogous exception one level up would put successive low hits at the fifth and eleventh primes, 11 and 31. A bar of 20 beats would violate the width condition. As a result the width, the low hits and the simultaneous low and high hits must all be positive multiples of six. Past 3 at most two out of each six integers can be prime. The compressed count therefore costs at least three times as many positions on the preceding track. Applying this twice to six gives 54. Each additional audible track introduces another compression step.

## Controls and open ground

- At 251, 257 and 263 the count takes the composite values 54, 55 and 56. Three equal bars of width six have one low hit each and no high hits. Dropping audibility changes the theorem.
- A 30-beat bar starting at 48 has six low hits and both parts sound. The divisibility tests pass. The low track cannot repeat three times because 59 is prime and 119 is composite.
- Two independent programs examined **every positive start and width with three complete bars inside 1 through 10,000,000**, including leading rests. Both found only (5, 6, 2) for (start, width, low hits). This is bounded computational evidence.

## Music

[Two Beats Early](two-beats-early.mp3) is an original 36.8-second stereo arrangement at 0.300 seconds per beat. The low and high drums carry the first two tests. The bell and plucked string carry tests three and four when present. Pitch, hand accents, the brush pulse, brass backing, reverb and reversed pickup are musical choices. Repetition in the theorem concerns hit locations only.

| Time | Passage |
| --- | --- |
| 0:00.2 | Two drums, 5–28 |
| 0:07.4 | Four voices, 5–28. The bell drops at 0:11.0 on 17. |
| 0:14.6 | Fourteen-beat bars, 350–391. Listen at 0:23.3 and 0:23.9. |
| 0:27.2 | Four voices return. A reversed chime leads into 17 at 0:30.8. |

## Unresolved

Can any other pair of audible tracks repeat three consecutive bars in the ordinary integer and prime-count score? A second example needs at least six low hits per bar and it cannot fit entirely within the scanned interval. The proof does not establish whether one exists. For three audible voices, see the later [630-beat lower bound](WIDTHS.md).
