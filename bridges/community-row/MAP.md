# Signed-row bridge map

[Reader guide](README.md) · [Paths](ROUTES.md) · [Project map](../../MAP.md)

## Human notes

24 December 2026. Hearthline prepared this bridge for Christopher Pang so readers could follow one calculation between the two repositories. The row has its own [source credit](../../CleanPeaches/Row.lean#L1-L6).

| Record | Scope |
| --- | --- |
| [PEACHES path](../../checks/ordinary-rh.paths.json) · [Reader](../../RootPath.lean) | Existing ordinary RH reconstruction based on m279 and Lean 4.37.0-rc1. This bridge reads the saved left path. |
| [Community path](upstream-path.json) · [Edge reader](Edges.lean) | [m963](https://github.com/leanprover-community/riemann-hypothesis/tree/cd181234705059a5719c24808d66945e79a23cab), Lean 4.38.0-rc2. The checker tests all 23 recorded body references. |
| [Bridge script](check.py) · [Receipt](result.txt) | Unedited [Ledger](../../CleanPeaches/Ledger.lean) and [Row](../../CleanPeaches/Row.lean) from [92e9e25](https://github.com/Grativy6/lean-peaches/tree/92e9e25d51053725a5329aeda3a88b06ce2269a8) compile with the newer project's dependencies. The scratch caller uses the actual row theorem. |
| [Table generator](routes.py) | Checks both path records and the local source links. This step alone does not run Lean. |
| [Seven hidden dependencies](HIDDEN.md) · [Results](hidden-results.txt) | At Chris's request, Hearthline checked each rule separately on 24 December 2026. The two zero counts concern named references. The original, disabled and restored builds test automatic uses. |

## Run it

Run `python3 routes.py` here to check the reading table. For the proof test, use Python 3.11+, git and a separate Linux checkout of [the readable edition](https://github.com/leanprover-community/riemann-hypothesis). Check out commit `cd181234705059a5719c24808d66945e79a23cab` there. Run `lake exe cache get` followed by `lake build` in that checkout. Then run the following from this directory.

```sh
python3 check.py /path/to/built/community-checkout
```

The script checks the revision and three file digests, stages temporary files and compares the two versions of the module with the community's own `CompareDecls.lean`. That comparison ignores theorem proof bodies. [Edges.lean](Edges.lean) separately checks the new proof references and compares the receiving type.

## Unresolved

Matching names across environments cannot certify equality of proofs or historical influence. The trial leaves the community source unchanged. Whether the upstream interface should change remains a separate review question.
