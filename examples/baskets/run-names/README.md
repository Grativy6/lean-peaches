# One test, two names

Branchline Systems · CLEAN PEACHES · A local PEAR by Christopher D. Pang with Hearthline · December 25, 2026

[Try the fictional case](index.html) · [Proof map](MAP.md) · [Common terms](common/RunNames.terms) · [Verification](results/Verification.txt)

## Human notes

Prompter asked for the least extra evidence needed to catch one test wearing two names. Chris asked for Lean and Rocq and for a check a stranger could inspect. The question of who accepted an input belongs in the human record. It does not change the theorem.

## The one-minute experiment

QA and Sales both write 98/100. Their reports cite S1 and S2. In one history, these names stand for two executions. In another, they stand for one. The example reuses the **separate** scenario from the earlier fictional Branchline proposal. That scenario is a variant of the original, in which Sales quoted QA directly. Neither scenario is real customer evidence.

1. Switch histories. The old checker sees two declared origins in both. The execution question stays open.
2. Select the correct comparison. The receiver can now distinguish the two cases. Only the answer to this particular question has to travel.
3. Accept a false comparison. The receiver sees exactly what a truthful message from the other history would show. The presenter knows what went wrong. The receiver cannot infer that from the same bytes.
4. Open the revision panel. One acceptance has no effect on the live reference. Two acceptances create a new revision, the old comparison no longer applies and the previous receipt remains available for export in this session. This is a local demonstration, without real signatures, storage or legal effect.

## What the bound buys

For one fixed pair, suppose the observable evidence admits both histories. Any guaranteed exact answer must distinguish them. Every deterministic function of identical inputs is identical. Reading, copying or endorsing just those inputs cannot add the missing distinction. A trusted comparison of the underlying occurrences can supply exactly one bit. If the original record already determines the answer the minimum is zero.

| Question | Exact fixed-width cost |
| --- | --- |
| One specific pair, same execution or different, both still possible | 1 bit from a source that actually distinguishes the two |
| Communicate same, different or unresolved | 2 bits when all three are possible |
| Give every execution a label before the pair is chosen | Least b with n ≤ 2^b, per label, for exact comparisons of arbitrary pairs without other information |
| Name 17 possible executions | 5 bits per label |

The first answer counts the information in the conclusion. It assumes the question, report versions, namespace, method and meaning of one execution are already shared. It does **not** price obtaining the evidence, identifying the pair, encoding the rest of a receipt or establishing who is entitled to attest. Variable-length messages, a prearranged side channel and tolerated errors are different models.

## Where does that bit come from?

A concrete method is to ask the holder of a register to trace both report entries to the original execution rows, then return only whether they refer to the same row. Use the same register, event definition and revision for both lookups. Keep an inspection route available to the parties' chosen reviewer. A name, content digest, timestamp, model, operator or matching answer by itself does not define one execution.

The process must rule out two failure modes. A single occurrence can be split across aliases. Two occurrences can be merged under one reused tag. Raw equality works exactly when both are ruled out. Multiple tags for the same run are repairable by a correct translation table when no tag conflates different runs. A lookup using only a conflated tag cannot recover the missing distinction. A false split in a trusted register can still fool both readers.

## How a review stops

| Evidence | Second matching execution under this profile |
| --- | --- |
| Reports disagree or a common answer-bearing dependency is already established | No. Keep any conflict visible. |
| An accepted comparison says same and there is no opposing comparison | No |
| Only distinct names, a stale comparison, conflicting comparisons, or unresolved paths without a decisive negative | Open |
| Matching answers, complete disjoint declared paths, a scoped comparison saying different and no contrary evidence | Yes, conditional on those inputs |

In this profile the separate comparison is an additional condition for a positive result. One accepted comparison saying “same” can rule it out even if another source is missing. A yes does not establish statistical independence, quality, differing test populations or the product claim. A reviewer can dispute the supplied links and the comparison. No credential or authority is an argument to the mathematical rule.

The human agreement may refer to a version of this study. A private draft, proposal or agreement cannot change the study. Corrections should keep a reference to the earlier revision. The page illustrates that separation with fictional actions. No statement in this kit establishes a contract, insurance coverage, regulatory status or the trustworthiness of the person supplying a fact.

## Replay

The HTML is an offline simulation. Its raw graph computation uses the included local JavaScript reader. Save a receipt from the page. Use the second command below with its actual path. An exact rerun checks consistency with the stated inputs. The underlying truth is a separate question.

~~~sh
python3 -B example/run_identity.py
python3 -B example/replay.py example/samefact.json
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B drift.py
~~~

Python 3.11+ runs the first three. Full replay used Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean and Rocq 9.3.1 with Lia, its standard library and rocqchk. The product cross-check in check.py also uses Node 22 or later. The last script reconstructs the two earlier proof sources, tests the conflicting six-bit meanings directly and repeats the same change against the new guard. Use --only lean or --only rocq for one side. The programs read local data and require no network or account.

## Unresolved

What binds a particular real entry to a particular real event? Who observed it, what did the recorder omit, and how should a recipient challenge it? The proof states the requirement for an exact answer. It cannot invent the missing observation.
