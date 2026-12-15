"""Check exact examples and compare the message price in the local Rust reader."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check import Q, n, neg, times, s, c, add, observed, missing, require

HERE = Path(__file__).resolve().parent
ROOT=Path(os.environ.get("CLEAN_PEACHES_READER","reader/target/debug/clean-peaches-reader")).resolve()


def residual(x, y, j):
    u = add(c(j), neg(s(2*j)))
    v = add(c(2*j), neg(s(j)))
    return times(times(n(2), s(3*j)), add(times(x, u), times(y, v)))


def replay(directory):
    file = HERE/"missing.board.json"
    data = json.loads(file.read_text())
    reader = ROOT.resolve()
    print("Rust reader", sha256(reader.read_bytes()).hexdigest())
    print(file.name, sha256(file.read_bytes()).hexdigest())
    coeff = {"flat": (n(0), n(0)), "dip-3": (n(0), n(Q(-1, 2))),
             "dip-7": (n(0, Q(-1, 4)), n(Q(1, 4))),
             "dip-11": (n(0, Q(1, 4)), n(Q(1, 4)))}
    require(sorted(row["id"] for row in data["states"]) == sorted(coeff), "profiles")
    values = {}
    for row in data["states"]:
        name = row["id"]
        x, y = coeff[name]
        require(add(times(x, x), times(y, y)) == n(0 if name == "flat" else Q(1, 4)), name)
        require(all(residual(x, y, j) == n(0) for j in observed), name)
        require(row["reading"] == "|".join(["10"]*9), name)
        triple = [add(n(10), residual(x, y, j)) for j in missing]
        require(all(r[1] == 0 and r[0].denominator == 1 for r in triple), name)
        vals = [int(t[0]) for t in triple]
        require(sum(vals) == 30, name)
        answers = ["10", "yes" if vals == [10,10,10] else "no", str(vals[0]), name]
        require(row["answers"] == dict(zip(data["questions"], answers, strict=True)), name)
        print(name, vals)
        values[name] = vals
    path = directory/"current.board.json"
    for i, expected in enumerate(((1,2,3,4), (1,1,1,2), (1,1,1,1))):
        if i:
            for row in data["states"]:
                row["reading"] += "|"+str(values[row["id"]][i-1])
        path.write_text(json.dumps(data))
        result = {}
        for key, need in zip(data["questions"], expected, strict=True):
            groups = {}
            for row in data["states"]:
                groups.setdefault(row["reading"], set()).add(row["answers"][key])
            require(max(map(len, groups.values())) == need, key)
            out = json.loads(subprocess.check_output(
                [reader, "--receipt", path, key]))
            require((out["states"],out["reachable_readings"],out["labels_needed"],out["fixed_width_bits"])
                    == (4,len(groups),need,(need-1).bit_length()), key)
            decoder = {r["reading"]:r["answers_in_label_order"] for r in out["decoder"]}
            labels = {r["state"]:r["label"] for r in out["receipts"]}
            for row in data["states"]:
                msg = labels[row["id"]]
                require(0 <= msg < need and decoder[row["reading"]][msg] == row["answers"][key], key)
            result[key] = (need-1).bit_length()
        print(9+i, "marks", result)
    print("Twelve Rust prices and every decoded answer agreed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=HERE, prefix="price-") as folder:
        replay(Path(folder))
