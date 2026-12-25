# A recipe for growing a peach 🍑

*Christopher D. Pang with Hearthline (ChatGPT) · December 24, 2026*

[Elevator trilogy](README.md) · [Bulletin board](../../WORKSHOP.md#the-elevator-trilogy) · [Lean PEACHES](../../README.md)

> Can you stand on the other side of the floor and keep up as up?

That was Chris’s way into a conversation about division by zero. The most useful words turned out to be **keep up as up**. Without them, somebody turns the room over, declares victory and goes home.

A peach starts with a thought experiment you can tell another person. A good one comes back from the proof with something new for that person to try.

## 1. Intuition

Find the part that bothers you. Say it in the fewest words that keep the difficulty intact.

*If the answer is zero every time, how could I possibly tell what I started with?*

## 2. Analogy

Give the difficulty a physical home. Imagine a building where the distance between successive floors is zero. Given only your height above the lobby, can you tell which floor button you pressed?

Someone puts a number on the elevator display. Excellent. Now ask **where the display got that number**. You just found an extra information channel.

## 3. Story

Give a person in the scene a job and decide what they can see. A lab observer tracks a moving elevator. Their ruler reports only whole meters, rounding down. All sixteen floor marks initially read zero.

Here the analogy breaks in a productive way. Multiplication by zero gives every input the very same output. Our marks still occupy sixteen different positions. The observer can wait.

## 4. AI

Ask an AI collaborator to try to break the best guess. Give it the rules of the room and ask for two histories the observer could confuse.

> Keep the ruler. Keep the motion. Give me a sampling schedule where every reading changes and I still learn nothing about the floor.

Look once per meter. Every floor produces 0, 1, 2, 3, … forever. Now there is a precise question to ask about *when* to look.

## 5. Mathematics

Name what varies. Let one meter contain $N$ positions, one tick advance the elevator by $1/N$ meter, and the observer look every $s$ ticks starting at zero.

Guess which strides work. Then ask for both directions. What forces success? What pair of floors defeats every attempt if the condition fails?

For the elevator, $d=\gcd(s,N)$ is the size of each group of floors that will always agree. A single observer can recover every floor exactly when $d=1$.

## 6. Lean

Write down what the observer receives. Make the successful decoder use only that record and the known rules. For the opposite direction, exhibit the collision.

Check the [classification](EveryThirdTick.lean) in `EveryThirdTick.StrideStory.forever_iff` and the [replay instructions](README.md#replay). Read the statement aloud in the language of the story. Did a starting position, an exact clock or a second observer slip in for free?

## 7. Return to the story

Send four observers to the elevator. All four must look only once every four ticks. What can they learn together?

Start them on ticks 0, 4, 8 and 12. They all miss the same positions. **Move their starting times to 0, 1, 2 and 3.** Together they can now identify every floor. Each person still works at exactly the same pace.

[Try the four starts](Every-Third-Tick.html#observers) in the offline experiment. The theorem has changed what you would tell the people in the room to do.

## Take it somewhere else

Pick a story of your own. Fill in the first three lines before asking for help.

- The observer needs to know ___.
- They can see ___, and must keep ___ fixed.
- I think these two different situations would look identical to them ___.
- Find the smallest example that breaks my guess.
- What condition is necessary and sufficient? What survives when it fails?
- Can we prove the statement and independently replay its smallest cases?
- What can the observer try now that we would never have suggested at the start?

If the story and the proof disagree, keep that disagreement. It might be the next peach.
