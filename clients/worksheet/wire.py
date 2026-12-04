"""Exact local JSON and process transport shared by both worksheet formats."""

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import subprocess
import sys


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


def check_sources(root, manifest, expected, paths):
    body = (root / manifest).read_bytes()
    if digest(body) != expected:
        raise ValueError(
            "The local source manifest differs from the selected checker subject."
        )
    pins = {
        name: h
        for h, name in (line.split("  ", 1) for line in body.decode().splitlines())
    }
    for name in paths:
        if digest((root / name).read_bytes()) != "sha256:" + pins.get(name, ""):
            raise ValueError(f"The source of {name} differs from the selected release.")


def invoke(command, raw, *args):
    proc = subprocess.run([*command, *args], input=raw, capture_output=True)
    if proc.returncode:
        raise ValueError(proc.stderr.decode("utf-8", errors="replace").strip())
    return proc.stdout
