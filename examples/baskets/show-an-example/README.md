# Show me another case

Christopher D. Pang with Hearthline · PEAR workshop · 25 December 2026

[Open the exhibit](index.html) · [Proof map](MAP.md) · [Paired terms](common/ShowAnother.terms) · [Rust formatter](rust/presenter.rs)

## Human notes

Our previous simulator could show a reviewer a different case consistent with the same public exchange. We warned that this was debugging output. How much damage could showing that example actually do?

Start from the three valid input pairs behind conversation 10001 in *The third explanation*. The buyer is 001. The supplier could be A (000), B (010) or C (110). All three give exactly the same clear conversation.

The public artifact names B. Its author promises this example differs from the real case. The filename says method-A. That method always shows A unless A is the real case, when it shows B. **The filename and the example together identify A.** Turn off the method label. B is still ruled out, but now either A or C could have been real.

This is a one-release model with a known finite candidate list. Connections to prior examples are for the explanation. The proof only needs the number of distinct candidates.

## Two sharp limits

Every admissible original must yield a different admissible example. Count possible original cases behind each reachable public output. The guarantee is the minimum such count. A rule, an example and the identity of a private choice are different pieces of information.

| Original cases | Best guarantee with one public fixed rule | Best guarantee with one unobserved binary choice | Worst case if the example method is named in our two-rule display |
| ---: | ---: | ---: | ---: |
| 2 | 1 | 1 | 1 |
| 3 | 1 | 2 | 1 |
| 4 | 2 | 3 | 1 |
| 17 | 8 | 16 | 1 |

**Fixed rule.** For n ≥ 2, the optimum is floor(n/2). At least two outputs must occur. Otherwise the constant example would be shown when it was itself the real one. Inputs giving different outputs form disjoint groups. If every output could represent k cases, two groups would already require 2k distinct originals. Split the originals as evenly as possible. For each group always show a fixed member of the other group. The smaller group earns the bound.

**One unobserved choice.** The two rules are known and either rule is possible on every input. The viewer sees the selected example, without the method, or any other evidence of the choice. The optimum is n−1. The promise itself rules out the displayed case. To achieve the bound, use methods “prefer A, otherwise B” and “prefer B, otherwise A.” Every original except A can yield A. Every original except B can yield B. The number of compatible originals counts distinct originals, even when both choices would support the same inference.

With one candidate no different example exists. With zero candidates there are no releases and the universal obligations hold vacuously. These are counts of logical alternatives. The results make no claim that alternatives are equally likely, and no one has to trust the selection mechanism on the strength of a filename.

## What to do differently

Before sharing an audit, ask what the example is supposed to establish. If the audience only needs evidence of ambiguity, publishing a set of compatible examples that may include the real one avoids the promise that any displayed example is known to be false. That is a different publication rule. The optimality theorems here concern a guaranteed different example.

Distinguish information intended for a reviewer from information intended for wider distribution. A method name can travel in a filename, template, exported column or explanatory sentence. A method hidden in the display might still be known to the recipient by other means.

## Reproduce the observation

The Rust program simulates filenames as text. It creates no reports on disk. Use records of the form mode, n, actual case index starting at zero, and binary choice. Modes fixed, hidden, and file mean balanced fixed rule, unobserved choice and method label visible. In fixed mode the supplied choice is ignored.

~~~sh
scratch=$(mktemp -d)
rustc --edition=2021 rust/presenter.rs -o "$scratch/present"
printf 'hidden 3 0 0\nhidden 3 2 1\nfile 3 0 0\nfile 3 2 1\n' | "$scratch/present"
~~~

Both first records display “1 example.txt”. The latter two display the very same example index 1 with different method labels.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

## Unresolved

If an auditor has to show more than one distinct counterexample, how large a guarantee can a fixed policy still give? Repeated disclosures to an audience that can compare files also need a new analysis.
