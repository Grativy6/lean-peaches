"""A named edit form for people and agents. Rust owns the calculations."""

import argparse
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
# These are the names in the public Rust edit protocol. The tuple lists the
# field names and numerical domains used by this portable form.
FIELDS = {
    "row.bundles": {
        "coordinate": (("column", "column"), ("new_length", "integer")),
        "coefficient": (("column", "column"), ("new_coefficient", "integer")),
    },
    "row.slope": {
        "old-reading": (("old_reading", "integer"),),
        "displacement": (("coordinate_change", "integer"),),
        "new-reading": (("new_reading", "integer"),),
    },
    "fibre.address": {
        "shift": (("new_shift", "integer"),),
        "old-address": (("old_hook", "integer"),),
        "new-address": (("new_hook", "integer"),),
        "measure": (("old_hook", "integer"), ("weight", "nonnegative")),
        "remeasure": (("old_hook", "integer"), ("weight", "nonnegative")),
        "unmeasure": (("old_hook", "integer"),),
    },
    "box.scale-reading": {
        "dimension": (("dimension", "positive_integer"),),
        "factor": (("factor", "positive"),),
        "at-most": (("upper_bound", "nonnegative"),),
        "exact": (("unit_amount", "nonnegative"),),
    },
    "ideal.allowance": {
        "index": (("index", "positive_integer"),),
        "coordinates": (("count", "positive_integer"),),
    },
}


@dataclass(frozen=True)
class Number:
    text: str


def read_json(data):
    def unique(pairs):
        obj = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"Repeated field {k!r}.")
            obj[k] = v
        return obj

    def invalid(value):
        raise ValueError(f"Expected an exact JSON value, received {value}.")

    return json.loads(
        data,
        object_pairs_hook=unique,
        parse_int=Number,
        parse_float=Number,
        parse_constant=invalid,
    )


def source(path):
    return sys.stdin.buffer.read() if path == "-" else Path(path).read_bytes()


def compact(value):
    """Serialize a decoded ticket with every original numeric literal intact."""
    if isinstance(value, Number):
        return value.text
    if isinstance(value, list):
        return "[" + ",".join(compact(x) for x in value) + "]"
    if isinstance(value, dict):
        return (
            "{"
            + ",".join(
                json.dumps(k, ensure_ascii=False) + ":" + compact(v)
                for k, v in value.items()
            )
            + "}"
        )
    return json.dumps(value, ensure_ascii=False)


def digest(raw):
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def engine(executable, indexes):
    if executable:
        command = [executable]
    elif shutil.which("clean-peaches-reader"):
        command = ["clean-peaches-reader"]
    else:
        command = [
            "cargo",
            "run",
            "--quiet",
            "--locked",
            "--manifest-path",
            str(ROOT / "reader/Cargo.toml"),
            "--",
        ]
    for index in indexes:
        command.extend(["--index", index])
    return command


def invoke(command, raw, *args):
    proc = subprocess.run([*command, *args], input=raw, capture_output=True)
    if proc.returncode:
        raise ValueError(proc.stderr.decode("utf-8", errors="replace").strip())
    return proc.stdout


def describe(command, data):
    consult = read_json(invoke(command, data, "--consult", "-"))
    work = consult.get("work")
    if not work or work["question"] not in FIELDS:
        raise ValueError("Open a worked request with its original inputs.")
    key, args = work["question"], work["input"]
    if key == "row.bundles":
        current = {
            "columns": [
                {"column": i // 2 + 1, "coefficient": args[i], "length": args[i + 1]}
                for i in range(0, len(args), 2)
            ],
            "reading": work["reading"],
        }
    elif key == "row.slope":
        current = dict(zip(("old_reading", "coordinate_change", "new_reading"), args))
    elif key == "fibre.address":
        current = {
            "requested_board": args[0],
            "requested_hook": args[1],
            "shift": work["shift"],
            "old_hook": work["old_address"],
            "new_hook": work["new_address"],
            "observations": args[3:],
            "weight": work["mass"],
        }
    elif key == "box.scale-reading":
        current = {
            "dimension": args[0],
            "factor": args[1],
            "unit_relation": work["relation"],
            "unit_amount": args[-1],
        }
    else:
        current = {"index": args[0], "selected_coordinates": args[1]}
    parent = digest(data)
    branches = []
    for field, parameters in FIELDS[key].items():
        properties = {"field": {"const": field}, "on": {"const": parent}}
        for name, kind in parameters:
            spec = numerical_schema(kind, len(current.get("columns", [])))
            properties[name] = spec
        branches.append(
            {
                "type": "object",
                "properties": properties,
                "required": ["field", *(n for n, _ in parameters)],
                "additionalProperties": False,
            }
        )
    return {
        "profile": "clean-peaches.edit-form/1",
        "on": parent,
        "question": key,
        "current": current,
        "caller": consult["record"]["entry"]["handoff"]["receiver"],
        "schema": {"oneOf": branches},
    }


def numerical_schema(kind, columns):
    if kind == "column":
        # With no columns, there is no reachable edit to that row.
        return (
            {"enum": [v for i in range(1, columns + 1) for v in (i, str(i))]}
            if columns
            else {"not": {}}
        )
    if kind in ("integer", "positive_integer"):
        positive = kind == "positive_integer"
        numeric = {"type": "integer", **({"minimum": 1} if positive else {})}
        pattern = r"^[+]?[0-9]*[1-9][0-9]*$" if positive else r"^[+-]?[0-9]+$"
        return {"anyOf": [numeric, {"type": "string", "pattern": pattern}]}
    text = {
        "type": "string",
        "pattern": r"^[+]?(?:[0-9]+/[0-9]*[1-9][0-9]*|[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)$",
    }
    if kind == "positive":
        text["not"] = {"pattern": r"^[+]?0+(?:\.0+)?(?:/[0-9]+|[eE][+-]?[0-9]+)?$"}
    return {
        "anyOf": [
            {
                "type": "number",
                **({"exclusiveMinimum": 0} if kind == "positive" else {"minimum": 0}),
            },
            text,
        ],
        "description": "An exact nonnegative value"
        + (" greater than zero." if kind == "positive" else ".")
        + " An integer, a finite decimal, or a quoted fraction with a positive denominator.",
    }


def scalar(value, kind, columns):
    if isinstance(value, Number):
        text = value.text
    elif isinstance(value, str):
        text = value
    else:
        raise ValueError(f"Expected a number for {kind}.")
    if kind in ("column", "integer", "positive_integer") and isinstance(value, str):
        if not re.fullmatch(r"[+-]?[0-9]+", text):
            raise ValueError(f"Expected an integer for {kind}.")
    if kind in ("positive", "nonnegative") and isinstance(value, str):
        if not re.fullmatch(
            r"[+]?(?:[0-9]+/[0-9]+|[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)", text
        ):
            raise ValueError(
                f"Expected a nonnegative decimal, integer or fraction for {kind}."
            )
    try:
        parsed = Fraction(text)
    except (ValueError, ZeroDivisionError) as err:
        raise ValueError(f"Invalid exact number {text!r}.") from err
    if kind in ("column", "integer", "positive_integer") and parsed.denominator != 1:
        raise ValueError(f"Expected a whole number for {kind}.")
    if kind == "column" and not 1 <= parsed <= columns:
        raise ValueError(
            f"The original row has {columns} columns; columns start at one."
        )
    if kind == "column" and isinstance(value, str) and text != str(parsed.numerator):
        raise ValueError("Use the printed column number.")
    if kind in ("positive_integer", "positive") and parsed <= 0:
        raise ValueError(f"Expected a positive value for {kind}.")
    if kind == "nonnegative" and parsed < 0:
        raise ValueError("A mass or an integral amount must be nonnegative.")
    return str(parsed)


def arguments(form, action):
    if not isinstance(action, dict) or not isinstance(action.get("field"), str):
        raise ValueError("Supply an object with a named field to change.")
    if "on" in action and action["on"] != form["on"]:
        raise ValueError("This edit names a different original worksheet.")
    field = action["field"]
    parameters = FIELDS[form["question"]].get(field)
    if parameters is None:
        raise ValueError(f"Field {field!r} does not belong to this worksheet.")
    names = {name for name, _ in parameters}
    if set(action) - {"on", "field"} != names:
        raise ValueError(
            f"For {field}, supply exactly: {', '.join(n for n, _ in parameters)}."
        )
    columns = len(form["current"].get("columns", []))
    return [field, *(scalar(action[n], kind, columns) for n, kind in parameters)]


def open_form(command, data):
    while True:
        form = describe(command, data)
        print(json.dumps(form["current"], indent=2, ensure_ascii=False))
        fields = list(FIELDS[form["question"]])
        if form["question"] == "row.bundles" and not form["current"]["columns"]:
            print("The row has no column to move.")
            return
        print("  ".join(f"{n}. {field}" for n, field in enumerate(fields, 1)))
        choice = input("Choose a field, or press Enter to finish: ").strip()
        if not choice:
            return
        try:
            field = (
                fields[int(choice) - 1]
                if choice.isdecimal() and 1 <= int(choice) <= len(fields)
                else choice
            )
            if field not in fields:
                raise ValueError("Choose one of the printed fields.")
            action = {"on": form["on"], "field": field}
            for name, _ in FIELDS[form["question"]][field]:
                action[name] = input(name.replace("_", " ") + " = ").strip()
            edit = arguments(form, action)
            report = read_json(invoke(command, data, "--json", "--change", "-", *edit))
            print("\n" + report["reading"] + "\n")
            # A new serialization has its own byte digest. It retains all old
            # numeric literals, explicit nulls, and the link to the prior bytes.
            data = compact(report["after"]["request"]).encode()
        except ValueError as err:
            print(str(err), file=sys.stderr)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "request",
        help="original request JSON, or - for standard input in noninteractive use",
    )
    cli.add_argument(
        "--reader",
        default=os.environ.get("CLEAN_PEACHES_READER"),
        help="path to the Rust reader",
    )
    cli.add_argument("--index", action="append", default=[])
    group = cli.add_mutually_exclusive_group()
    group.add_argument(
        "--form",
        action="store_true",
        help="emit the current fields and the edit schema",
    )
    group.add_argument(
        "--apply",
        metavar="EDIT",
        help="apply a named edit from a JSON file or - and emit the Rust record",
    )
    cli.add_argument(
        "--verify",
        metavar="RECEIVED",
        help="with --apply, compare a received record against this caller's edit",
    )
    cli.add_argument(
        "--lean",
        action="store_true",
        help="with --verify, have Lean check the concrete mathematical observation",
    )
    args = cli.parse_args()
    if args.verify and not args.apply:
        cli.error("--verify also needs an independently supplied --apply EDIT")
    if args.lean and not args.verify:
        cli.error("--lean requires a received record via --verify")
    if [args.request, args.apply, args.verify].count("-") > 1:
        cli.error("Use standard input for at most one document.")
    if args.request == "-" and not (args.form or args.apply):
        cli.error("Interactive use requires a request file.")
    data = source(args.request)
    command = engine(args.reader, args.index)
    if not args.form and not args.apply:
        open_form(command, data)
        return
    form = describe(command, data)
    if args.form:
        print(json.dumps(form, indent=2, ensure_ascii=False))
        return
    edit = arguments(form, read_json(source(args.apply)))
    actual = invoke(command, data, "--json", "--change", "-", *edit)
    if args.verify:
        received = read_json(source(args.verify))
        if read_json(actual) != received:
            raise ValueError(
                "The received record differs from the requested edit replay."
            )
        if args.lean:
            from lean_observation import check

            check(ROOT, read_json(data), form["question"], edit, received)
            print(
                "Lean checked the concrete mathematical observation on this worksheet."
            )
        print(
            "The received record matches this original worksheet, edit, and reader release."
        )
    else:
        sys.stdout.buffer.write(actual)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, EOFError) as exc:
        print(exc, file=sys.stderr)
        raise SystemExit(2)
