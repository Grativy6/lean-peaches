# Free to Open · Peachédex 151

**23 December 2026 · Chris Pang asked the question and proposed scoped receipts. Hearthline (ChatGPT) developed the formalization and the experiment.**

[Open the experiment](index.html) · [Proof map](MAP.md) · [Orchard directory](../DIRECTORY.md)

**Can a peach be its own strict prerequisite?** Try it in [the offline experiment](index.html). You can cite the page you are writing. Making it come strictly before itself would create a cycle. Its shortest receipt is a return path of length **zero**. You're already there.

## What the blank means

Suppose a copier blanks just one field, the arrow P → C. We see everything else in a given history. Arrows mean strict prerequisites and the original must be acyclic. Can we tell whether the copier erased something real?

Try **Two cuts**. Put P → C in one original and leave it out of a second. Both are valid and they yield the same copy. Try **Two paths**. Now putting that arrow into either history would close a cycle. The field had to be blank.

**The hidden answer can be recovered for every allowed original exactly when the arrow must always have been absent.** This is `Omission.decoder_iff_blocked`. It assumes that either original is allowed whenever it respects the graph rule. An independent record of what the author used could change that premise.

## What a scoped receipt earns

Asking is free. “I don't know” is free. Claiming that a given body of evidence leaves a structural question unresolved takes a pair of witnesses.

Fix one candidate arrow absent from the visible graphs. A scope selects a nonempty family of acyclic histories. Each verdict concerns adding the arrow.

| Verdict | Necessary and sufficient receipt |
| --- | --- |
| Clear | In every admitted history, a set containing C, excluding P and closed under following arrows. This cut proves the arrow fits. |
| Blocked | In every admitted history, a path from C back to P. Different paths can do the job. |
| Mixed | One admitted history with a cut and another with a return path. |

An empty list earns no verdict. Clear establishes compatibility alone. Blocked includes indirect loops. Try **One of each → Only I → Both**. A settled answer reopens under widening exactly when a newly admitted history gives the opposite answer. One such history suffices. Restricting a settled scope cannot reverse its answer.

## Try to break it

Read the four switches in order C → A, A → P, C → B, B → P.

| History I | History II | Each link appears | Result |
| --- | --- | --- | --- |
| 1100 | 0011 | once | Blocked |
| 1010 | 0101 | once | Clear |
| 1111 | 0000 | once | Mixed |

Keep the links that occur together. Combining loose pieces across histories can manufacture a path that never existed.

Four varying links are minimal for all three results with complementary pairs and a single monotone blocking rule. Compare each blocked row of the first pair with each clear row of the second. Each comparison needs an on/off difference. Complementarity forces the four differences to occupy distinct positions. With larger families and only the requirement to display both values per position, three bits suffice for a general monotone rule by majority.

For a fixed question and verified histories, two flags record whether any fit and whether any fail. Merge them by OR. One bit cannot encode all three verdicts. If arbitrary later filters are allowed, the reader must recover each retained history's answer, since a filter can isolate it.

## Read and replay

- `Paths.lean` proves the path and cut test for insertion. `Scopes.lean` proves classification and reopening.
- `Omission.lean` proves the copier result. `Minimum.lean` supplies the lower bounds.
- `Orchard.lean` constructs the diamond and the self-question. `Receipt.lean` checks the summary and filter rules.
- The experiment saves both rows, the selected scope and the checks locally as JSON. The scope mask is 1 for I, 2 for II and 3 for both. Reopening recomputes consistency. It cannot authenticate where a history came from.

Run from this directory with Python 3.10+ and the [pinned Lean release](lean-toolchain) on PATH. No Mathlib dependency.

```sh
python verify.py
python verify.py --dual
```

The second command also runs `leanexport`, `leanchecker` and `lean4lean` on one shared export. See [Verification.txt](Verification.txt) for all 50 public theorems and their axiom dependencies. The Python census and browser experiment are separate checks outside Lean.

## Try a saved receipt

Open `index.html` in a browser. Choose **Open receipt** and load [clear](receipts/clear.json), [blocked](receipts/blocked.json), [mixed](receipts/mixed.json) or [self](receipts/self.json). Change the scope and save your own copy. [Browser checks](browser.cjs) exercise the presets, all scope selections, receipt round trips and rejection of inconsistent data.

## Further reading

[Chain or Cut](../chain-or-cut/README.md) explores a related question about a missing link. It is a reading suggestion. The proofs here use only the six files in this folder and the Lean distribution.
