# No shorter list · proof and replay map

[Argument](README.md) · [Viewer](index.html) · [Shared statements](common/Shortest.terms) · [Primitive meanings](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. A conditional result about one aligned, fixed disagreement table. The declared bill and quotes are fictional. Application authority stays with the reviewer.

## Inspect the claims

[Lean](lean/Shortest.lean) · [Rocq](rocq/Shortest.v) · [Earlier line-item model](common/LineItems.terms) · [Verifier](verify.py)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| AfterLaw | 113 | 135 | Exactly the old survivors agreeing on the chosen item stay live. |
| StartLaw | 118 | 141 | With all quotes live the question is the earlier Passes predicate. |
| BaseLaw | 128 | 148 | No remaining slots require one live quote. |
| SpendLaw | 137 | 155 | Spend one slot on a named line, retaining all matches. |
| RestoreLaw | 151 | 169 | Reinsert a line known to agree with a surviving quote. |
| StepLaw | 166 | 177 | The lower-bound question is equivalent to checking each mismatch of a chosen live quote. |
| ChoiceLaw | 183 | 189 | Some live quote with all branches checked is necessary and sufficient. |
| ShorterLaw | 192 | 197 | A universal pass at a larger allowance includes every shorter review. |
| PositiveLaw | 197 | 204 | A positive minimum needs both the exhibiting lines and protection at one fewer slot. |
| EmptyLaw | 215 | 221 | An empty conflict is minimal exactly on the empty quote list. |
| NecessaryLaw | 229 | 231 | Every shortest conflict is irreducible. |
| UniqueLaw | 237 | 237 | Two smallest conflicts must have the same size. |
| ControlLaw | 241 | 243 | Lines 2 and 3 are irreducible. Line 1 alone is shortest on the same table. |

Line numbers count the checked source files. Minimum quantifies over every other slot count and every other choice. Positions outside the first t line indices are blanks. Delete moves the last slot into the position of the removed slot. Branch conditions operate on the resulting selection without any ordering assumption. The generated proof functions use zero-based indices.

## Local receipt

[Sample result](examples/demo/result.json) · [Generated Lean](examples/demo/Invoice.lean) · [Generated Rocq](examples/demo/Invoice.v) · [Saved run](results/Save.txt)

In the sample proofs find **claim_0**. The selected view eliminates each quote. The smaller-view proof starts at **lower0_0**. Follow the calls to **lower0_1** and **lower0_2**. Those names use the mask of the lines already inspected. A 1 in the Boolean grid marks a mismatch. Line 1 is the leftmost digit of each word and bit zero of an integer mask.

The [receipt command](certify.py) runs the [subset search](rust/invoice.rs) and [branch reader](rust/branches.rs) in debug and optimized builds. The [independent comparison](check.py) scans combinations in size order. A branch record gives the set of lines already used and a live quote number starting at one. When histories arrive at the same set, the generated proof checks equality of the active pools on the named indices before reusing a result.

The branch reader accepts the remaining budget followed by a grid. An answer beginning with **ok** lists the reached masks and supporting quote indices. A **refute** answer gives a mask fitting the budget that eliminates every quote. **invalid** signals bad syntax.

~~~sh
rustc --edition=2021 -Dwarnings -O rust/branches.rs -o branches
printf '%s\n' '1 3 110 101 011' '2 3 110 101 011' | ./branches
python3 -B certify.py --grid "3 110 101 011"
~~~

For a comparison, the command reconstructs proof sources from the supplied input and checks equality against the saved manifest and sources. It only compiles regenerated material. The visible source, interpretation of prices and authenticity of inputs need separate review. A large branching example may exceed proof checker resources. A run that fails partway supplies no checked receipt.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Use `python3 -B check_receipt.py` for two concrete TSV replays and the file controls.

## Evidence

- [Verification](results/Verification.txt). 26 shared terms, including 13 law statements. Lean’s two readers accepted one export containing 13 new public results and 52 earlier results. Rocq's 13 new proofs closed and rocqchk passed. Five altered claims failed per system.
- [Executable results](results/Execution.txt). 369,508 budget requests per Rust build across every table and budget from zero through four lines and quotes, plus targeted larger cases. Every proposed quote, required branch and returned counterexample was checked. Four damaged certificates and 14 malformed messages failed.
- [Proof generator](crosscheck.py) · [Concrete Lean](examples/Invoice.lean) · [Concrete Rocq](examples/Invoice.v) · [Log](results/Agreement.txt). The 13 examples include empty axes, one shared branch, a 17-line minimum and whole matches. Cases 2 and 3 use the longer-list control and triangle respectively. False claims include the very same irreducible pair that passes the earlier check, a missing branch, an eliminated quote, an uncovered quote and an invented match.
- [Receipt controls](check_receipt.py) · [Log](results/Receipt.txt). Two full TSV runs and negative checks for changed price, label, line endings, grid substitution, malformed values and individual receipt edits.
- [Browser](results/Browser.txt). Five offline widths and a 17-by-64 exercise. Desktop also checked 512 three-by-three tables and 610 reachable proof steps. The page is a separate script illustrating the choices.

## Unresolved

The tie count is an enumeration result. The theorem does not rank several equally short answers by fairness, sensitivity or review cost.
