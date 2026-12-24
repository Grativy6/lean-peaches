# Peachédex map

[Reader guide](README.md) · [Numbered collection](guide/INDEX.md) · [Evidence and replay](audit/README.md) · [Project map](../MAP.md)

## Human notes

23 December 2026 · Chris Pang and Chat Hearthline named the guide. Chris asked Hearthline to make it the entrance to Lean PEACHES. Gen 2 opens with The Pitch and the Weld at #152 and One More Reply at #153. The first 151 entries retain their accession order, including Free to Open at #151. The gallery has its own workshop numbering. One destination may contain several experiments.

24 December 2026 · [Every Timestamp](guide/154.md) follows #153. Hold the event order fixed and change which entries belong together.

The published studies retain their credit and revision links. The four entries where individual attribution was uncertain mark it as unconfirmed. First questions, suggested walks and depth judgments are editorial. The three reading links into #152 and the links from #152 to #153 and from #153 to #154 are suggestions by the study authors. None asserts a Lean dependency.

## Machine routes

1. Open [index.json](index.json) and choose an ID. Open the Markdown path there for an individual entry. To read all fields, look up the integer ID in the `cards` array of [catalog.json](catalog.json). Paths inside the data start at this directory.
2. For evidence, follow the card’s `proof`, `guide`, `experiment` and `record`. A null proof indicates a demonstration. Study-level replay notes and checksums are labeled separately from named results. Use the pinned source for full statements. A card can concern several results.
3. For relationships, filter the master `edges` by `from` or `to`. The analogy kind has no direction. A walk neither requires nor certifies a prerequisite.
4. For a comparison use [original pairs](data/pairs.json) and [wider evidence](data/gaps.json). An absent pair is outside that comparison. See the [graph schema](audit/README.md#data-layout).

The interactive routes are `index.html#peach/154`, `index.html#tree/17`, `index.html#trace?from=116&to=150`, `index.html#gaps/12-150` and `index.html#gate`. [Free to Open](specimen-151/index.html) also keeps its original one-entry reading and proof graph. Its local reading mark is separate.

## Maintain the edition

The master stores 154 cards and 497 links. Append a new stable ID, supply the pinned evidence and record how any relationship was earned. Keep existing IDs and workshop numbers. Review the depth against the central claim. Supply an alternative first move if that claim needs background. Keep unpublished studies and private paths out of the inputs. Update the counts and examples in the editorial pages when the inventory changes.

Run from this directory with Python 3.11 or newer.

```sh
python -B build.py --write
python -B verify.py
```

[build.py](build.py) generates the numbered entries, the other guides, the vector cover, the compact index and the browser data from the catalog and measured tables. The other assets implement navigation and the graph experiments. [verify.py](verify.py) checks reproducibility, data agreement, evidence locators, source bytes and directed graphs. The [companion shelves](companions/README.md) document the exact published copies reused offline. The public archive does not require a private checkout.

## Unresolved

The ratings need independent first-time readers. The reference graph covers a declared selection of the warning lab. Missing historical evidence, proofs in other editions and independent proof strategies require separate sources.
