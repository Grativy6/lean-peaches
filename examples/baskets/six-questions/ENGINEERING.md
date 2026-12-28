# A check for the example exporter

[Open the controlled example](index.html#send) · [Original B13 exhibit](../show-an-example/index.html) · [Replay](MAP.md)

Take the output of a decision tool and ask it for another case giving exactly the same response. The tool promises to show a different case. Which distinctions can leave through the example?

## First test

Start with the original tree and transcript 10001. The buyer’s list is 001 throughout. Label supplier lists 000, 010 and 110 as A, B and C in that order. Choose A as the actual case and Prefer A as the method. Prefer A normally shows A, but if A was real it shows B. Prefer B reverses those roles.

| Public evidence | Remaining originals |
|---|---|
| The transcript alone | A, B, C |
| The transcript and example B, with either method possible | A, C |
| The same example B and a filename that says Prefer A | A |

The two displayed examples in the last rows are identical. The filename makes the difference. For a positive control choose method B, which can show B whether A or C was real. The mere presence of a label does not force every instance to be unique.

## At a real interface

Freeze which observations the reviewer is allowed to receive before choosing the implementation. Compare two runs with the same allowed fields but different histories. Record the full visible result, including the output name, timing, status fields and whether a follow-up request appears. If the allowed fields alone keep two histories possible but the full observation singles out one, capture the field that first distinguished them.

If a reviewer needs only evidence that alternatives exist, one option is to show the complete compatible set with no promise that a named entry was definitely different. That changes the disclosure rule. It still may reveal the whole buyer list, and the suitability of publishing that set requires separate judgment.

The workshop simulates a single report on invented data. The example filenames are strings, no real files are sent, and no implementation on hardware or another physical device was exercised.
