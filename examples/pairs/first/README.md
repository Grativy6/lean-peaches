# Rebuild a Gen 1 pair

[Back to the baskets](../README.md) · [Find a kit by question](../../../peachedex/guide/BASKETS.md) · [Restorer](restore.py) · [First verifier](verify.py) · [Second verifier](room-b/verify.py)

The first 151 studies have 151 paired selections and one additional comparison on #001. A result can cover a limited claim or a finite certificate. The numbered card keeps its original proof, authorship and limits. Each companion explains what it contributes.

## Inspect without a proof installation

From the repository root, run one of the following commands with Python 3.11 or later.

~~~sh
python3 -B examples/pairs/first/restore.py two-trails
python3 -B examples/pairs/first/restore.py radix
python3 -B examples/pairs/first/restore.py
~~~

The last command checks all 126 kits. Files imported by several studies are stored once where possible. A kit’s `imports.json` maps the expected local path to a repository file and a SHA-256 value. The tool checks the bytes, restores names in temporary storage and runs the owning verifier’s statement check. Each temporary copy is discarded after use. The local paths in source records describe earlier author-side runs. Only the import map supplies actual locations to the restorer.

## Replay the proof

Use Linux with Lean 4.37.0-rc1, leanexport, leanchecker, lean4lean, Rocq 9.3.1 with its standard library and rocqchk on PATH. Check each recipe for required support, original-client settings and version pins. Some kits require a built Mathlib at revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and its package directories in LEAN_PATH. The extra readers of a Lean export share that same export.

~~~sh
python3 -B examples/pairs/first/restore.py two-trails --prove
python3 -B examples/pairs/first/restore.py radix --prove
~~~

Most people can begin at [Two trails](two-trails/README.md). Compare the [extra one-bit width test](room-b/radix/README.md). An exact check through a thousand widths can still miss a rule that first changes on width 1,001.

## Credits and scope

Christopher D. Pang directed the work. The two Hearthline rooms prepared the paired selections and tests. Each study links to its earlier credit. Preserve source and license notices, including [the mirror data](mirrors/CREDIT.md), [APCI](meter/APCI-LICENSE-SCOPE.md) and [the decoder’s upstream files](shared-decoder/UPSTREAM-LICENSE.txt). The verifiers check the formal inputs. Local research notebooks and workshop-specific demonstration scripts are outside this replay.
