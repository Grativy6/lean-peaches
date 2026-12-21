"""Extended six plus four check. See TEN.md."""

import os, subprocess, tempfile
from pathlib import Path
from try_ten import checks
from replay import root
from shifts import prepare, check

if __name__ == "__main__":
    if not __debug__:
        raise ValueError("Assertions required")
    checks()
    with tempfile.TemporaryDirectory(prefix="ten-masks-") as tmp:
        d = Path(tmp)
        prepare(d / "masks")
        subprocess.run(
            [
                os.environ.get("CXX", "g++"),
                "-O3",
                "-std=c++17",
                "-fsanitize=undefined",
                "-fno-sanitize-recover=all",
                str(root / "check/masks.cpp"),
                "-o",
                d / "scan",
            ],
            check=True,
        )
        with (d / "masks").open("rb") as inp, (d / "hits").open("wb") as out:
            subprocess.run([d / "scan"], stdin=inp, stdout=out, check=True)
        check(d / "hits", d / "masks")
