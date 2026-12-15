"""Four exact angle choices. Compare the probe and room frames.
Run python3 -B read_frame.py with CLEAN_PEACHES_READER set.
"""
from copy import deepcopy
from hashlib import sha256
import json
from math import cos, sin, pi, sqrt
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT=Path(os.environ.get("CLEAN_PEACHES_READER","reader/target/debug/clean-peaches-reader")).resolve()


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def verify_rows(board):
    expected = {a+"."+b for a in ("plus", "minus") for b in ("forward", "back")}
    rows = board["states"]
    require(sorted(row["id"] for row in rows) == sorted(expected), "missing or duplicate profiles")
    for row in rows:
        name = row["id"]
        s = 1 if name.startswith("plus.") else -1
        eps = 1 if name.endswith(".forward") else -1
        delta = eps*pi/16
        p, q = cos(s*pi/4+2*delta), sin(s*pi/4+2*delta)
        u, v = 1, eps

        def true(t):
            return 10+p*cos(2*t)+q*sin(2*t)+(u*cos(4*t)+v*sin(4*t))/2

        def instrument(t):
            return 10+cos(2*t-s*pi/4)+sqrt(2)*cos(4*t)/2

        for j in range(720):
            t = j*pi/360
            require(abs(true(t+delta)-instrument(t)) < 2e-13, (name, j))
        relative = (p*p-q*q)*v - 2*p*q*u
        require(abs(relative+s*sqrt(2)) < 1e-14, name)
        require(10-1-sqrt(2)/2 > 8 and 2*pi*(2+2*sqrt(2)) < 32, "slope/floor")
        require(abs(true(delta)-10-sqrt(2)) < 1e-14 and
                abs(true(pi/4+delta) - (10 if s==1 else 10-sqrt(2))) < 1e-14, name)
        require(row["reading"] == "10+sqrt(2)|"+("10" if s==1 else "10-sqrt(2)"), name)
        values = ["+" if v>0 else "-", "+" if relative>0 else "-", "yes", name]
        require(row["answers"] == dict(zip(board["questions"], values)), name)
    print("Four profiles checked at 720 angles each, plus exact-choice identities.")


def replay(board, tmp):
    reader = ROOT.resolve()
    print("Rust reader", sha256(reader.read_bytes()).hexdigest())
    path = tmp/"augmented.board.json"
    for title, expected in [("first", (1,1,0,2)), ("both", (1,0,0,1)), ("calibrated", (0,0,0,0))]:
        data = deepcopy(board)
        for row in data["states"]:
            if title == "first":
                row["reading"] = row["reading"].split("|")[0]
            if title == "calibrated":
                row["reading"] += "|" + row["id"].split(".")[1]
        path.write_text(json.dumps(data))
        costs = {}
        for key, bits in zip(data["questions"],expected,strict=True):
            groups = {}
            for row in data["states"]:
                groups.setdefault(row["reading"],set()).add(row["answers"][key])
            size = max(map(len, groups.values()))
            result = json.loads(subprocess.check_output(
                [reader, "--receipt", path, key]))
            require((result["states"],result["reachable_readings"],result["labels_needed"],
                     result["fixed_width_bits"]) == (4,len(groups),size,bits), key)
            labels = {r["state"]:r["label"] for r in result["receipts"]}
            decoder = {r["reading"]:r["answers_in_label_order"] for r in result["decoder"]}
            for row in data["states"]:
                i = labels[row["id"]]
                require(0<=i<size and decoder[row["reading"]][i] == row["answers"][key], row)
            costs[key] = bits
        print(title, "extra fixed-width bits", costs)


if __name__ == "__main__":
    file = HERE/"frame.board.json"
    board = json.loads(file.read_text())
    print(file.name, sha256(file.read_bytes()).hexdigest())
    verify_rows(board)
    with tempfile.TemporaryDirectory(dir=HERE, prefix="read-") as folder:
        replay(board, Path(folder))
    print("12 Rust questions and each decoded answer agree.")
