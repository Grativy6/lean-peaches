"""Choose a named slip and independently check its complete set of possible answers."""

from pathlib import Path
import re
import subprocess
import sys
import tempfile

from wire import Number, check_sources, compact, digest, invoke, read_json

PROFILE = "clean-peaches.receipt-form/1"
COMPLETE = "All named states are listed and every decoder cell has a witness."
OPEN = "All decoder rows are listed. Additional unlisted states may witness any cell."
EDITS = ("add-to-y", "subtract-from-y")


def is_packet(data):
    return (
        isinstance(data, dict)
        and data.get("profile") != "clean-peaches.consult/1"
        and "decoder" in data
        and "receipts" in data
    )


def form(command, raw):
    info = read_json(invoke(command, raw, "--receipt-info", "-"))
    if info["receipt_sha256"] != digest(raw):
        raise ValueError("The reader examined a different packet.")
    operations = (
        ["read-state", *EDITS] if info["question"] == "x-even" else ["read-state"]
    )
    branches = []
    for field in operations:
        props = {
            "field": {"const": field},
            "on": {"const": info["receipt_sha256"]},
            "question": {"const": info["question"]},
            "state": {"enum": info["states"]},
        }
        keys = ["field", "question", "state"]
        if field in EDITS:
            props["amount"] = {
                "anyOf": [
                    {"type": "integer"},
                    {"type": "string", "pattern": r"^[+-]?[0-9][0-9_]*$"},
                ]
            }
            keys.append("amount")
        branches.append(
            {
                "type": "object",
                "properties": props,
                "required": keys,
                "additionalProperties": False,
            }
        )
    return {
        "profile": PROFILE,
        "on": info["receipt_sha256"],
        "question": info["question"],
        "current": {
            k: info[k] for k in ("states", "coverage", "coverage_origin", "assumption")
        },
        "operations": operations,
        "checker_subject": info["checker_subject"],
        "schema": {"oneOf": branches} if info["states"] else False,
    }


def arguments(view, action):
    if not isinstance(action, dict):
        raise ValueError("Supply a named receipt action.")
    field = action.get("field")
    if field not in view["operations"]:
        raise ValueError(f"The available actions are {', '.join(view['operations'])}.")
    required = {"field", "question", "state"} | (
        {"amount"} if field in EDITS else set()
    )
    if set(action) - {"on"} != required:
        raise ValueError(
            "Supply the question and state, plus the signed amount for a row edit."
        )
    if action["question"] != view["question"]:
        raise ValueError(
            "The recipient asked a different question from the one on the packet."
        )
    if action.get("on", view["on"]) != view["on"]:
        raise ValueError("This action names different packet bytes.")
    state = action["state"]
    if state not in view["current"]["states"]:
        raise ValueError("The recipient's state is absent from the packet.")
    if field == "read-state":
        return ["--read-state", "-", state]
    amount = action["amount"]
    if type(amount) is int:
        amount = str(amount)
    elif isinstance(amount, Number) and re.fullmatch(r"-?[0-9]+", amount.text):
        amount = amount.text
    elif isinstance(amount, Number):
        from fractions import Fraction

        value = Fraction(amount.text)
        if value.denominator != 1:
            raise ValueError("The signed change to y must be an integer.")
        amount = str(value.numerator)
    if not isinstance(amount, str) or not re.fullmatch(r"[+-]?[0-9][0-9_]*", amount):
        raise ValueError("Give the signed change to y as a decimal integer.")
    return ["--row-y-edit", "-", state, field, amount]


def interact(command, raw, view):
    states = view["current"]["states"]
    print(f"Question: {view['question']}\n{view['current']['assumption']}")
    if not states:
        print("This packet lists no state to query.")
        return
    while True:
        print("  ".join(f"{i}. {s!r}" for i, s in enumerate(states, 1)))
        choice = input("Choose a state by number, or press Enter to finish: ").strip()
        if not choice:
            return
        try:
            if not choice.isdecimal() or not 1 <= int(choice) <= len(states):
                raise ValueError("Choose a printed state number.")
            state = states[int(choice) - 1]
            action = {
                "on": view["on"],
                "field": "read-state",
                "question": view["question"],
                "state": state,
            }
            print(
                invoke(command, raw, *arguments(view, action)).decode("utf-8").rstrip()
            )
            if view["question"] == "x-even":
                option = input(
                    "With x fixed, enter + to add to y, - to subtract, or Enter for another slip: "
                ).strip()
                if option:
                    if option not in ("+", "-"):
                        raise ValueError("Choose +, -, or Enter.")
                    action.update(
                        field="add-to-y" if option == "+" else "subtract-from-y",
                        amount=input("Amount: ").strip(),
                    )
                    print(
                        invoke(command, raw, *arguments(view, action))
                        .decode("utf-8")
                        .rstrip()
                    )
            print("The next query starts from the original packet.")
        except ValueError as err:
            print(str(err), file=sys.stderr)


def source_fields(source, structural_keys, reply, name):
    extras = {k: v for k, v in source.items() if k not in structural_keys}
    if (extras and reply.get(name) != extras) or (not extras and name in reply):
        raise ValueError(f"The reply changed the packet's {name}.")


def certify(root, raw, reply_bytes, view, action, args):
    """The recipient supplies packet, state, question and edit independently of the reply."""
    packet, reply = read_json(raw), read_json(reply_bytes)
    reading = action["field"] == "read-state"
    if action["question"] != packet["question"] or (
        not reading and action["question"] != "x-even"
    ):
        raise ValueError(
            "The recipient's question differs from the question supported by this operation."
        )
    state_reply = reply if reading else reply["source_state"]
    scope = OPEN if packet.get("coverage") == "open-roster" else COMPLETE
    if (
        state_reply["receipt_sha256"] != digest(raw)
        or state_reply["assumption"] != scope
    ):
        raise ValueError("The packet digest or coverage premise differs.")
    structural = {
        "question",
        "states",
        "reachable_readings",
        "labels_needed",
        "fixed_width_bits",
        "decoder",
        "receipts",
    }
    source_fields(packet, structural, state_reply, "source_report_fields")
    marks = [m for m in packet["receipts"] if m["state"] == action["state"]]
    if len(marks) != 1:
        raise ValueError("Expected one source slip with the requested name.")
    source_fields(
        marks[0], {"reading", "state", "label"}, state_reply, "source_state_fields"
    )
    rows = {row["reading"]: row for row in packet["decoder"]}
    for alternative in state_reply["possibilities"]:
        source_fields(
            rows[alternative["reading"]],
            {"reading", "answers_in_label_order"},
            alternative,
            "source_row_fields",
        )
    if "codebook_sha256" in packet:
        codebook = [
            "clean-peaches.codebook/1",
            packet["question"],
            [[name, rows[name]["answers_in_label_order"]] for name in sorted(rows)],
        ]
        h = digest(compact(codebook).encode("utf-8"))
        if (
            h != packet["codebook_sha256"]
            or state_reply.get("checked_codebook_sha256") != h
        ):
            raise ValueError(
                "The recipient's codebook differs from the one in the reply."
            )
    elif "checked_codebook_sha256" in state_reply:
        raise ValueError("The source supplied no codebook digest.")
    check_sources(
        root,
        "checkpoints/named-receipts.sources.sha256",
        view["checker_subject"],
        [
            "lean-toolchain",
            "lake-manifest.json",
            "CleanPeaches/Translation/Receipts.lean",
            "CleanPeaches/Translation/RowOnNine.lean",
            "CleanPeaches/Translation/ReceiptState.lean",
            *[
                "CleanPeaches/Translation/ReceiptState/" + n + ".lean"
                for n in (
                    "Syntax",
                    "Packet",
                    "Edit",
                    "ReadingChoices",
                    "RowReadingEdit",
                    "Extension",
                )
            ],
        ],
    )
    with tempfile.TemporaryDirectory(prefix="peaches-named-receipt-") as address:
        stage = Path(address)
        (stage / "packet.json").write_bytes(raw)
        (stage / "reply.json").write_bytes(reply_bytes)
        for field in ("question", "state"):
            (stage / (field + ".txt")).write_bytes(action[field].encode("utf-8"))
        if reading:
            declaration = 'def r : Reply := receiptReply% (include_str "reply.json")'
            claim = 'Exact p r (include_str "question.txt") (include_str "state.txt")'
        else:
            (stage / "operation.txt").write_bytes(args[-2].encode("utf-8"))
            (stage / "amount.txt").write_bytes(args[-1].encode("utf-8"))
            declaration = 'def r : EditReply := receiptEdit% (include_str "reply.json")'
            claim = 'ExactEdit p r (include_str "state.txt") (include_str "operation.txt") (include_str "amount.txt")'
        path = stage / "Recipient.lean"
        path.write_text(
            "import CleanPeaches.Translation.ReceiptState\nopen ReceiptLab\nnamespace Recipient\n"
            "set_option maxHeartbeats 2500000\nset_option maxRecDepth 16384\n"
            'def p : Packet := receiptPacket% (include_str "packet.json")\n'
            + declaration
            + "\ntheorem received : "
            + claim
            + " := by decide\n#print axioms received\nend Recipient\n",
            encoding="utf-8",
        )
        result = subprocess.run(
            ["lake", "env", "lean", "-j2", "-DwarningAsError=true", str(path)],
            cwd=root,
            capture_output=True,
        )
        if result.returncode:
            raise ValueError(
                "Lean could not establish both directions of the received answer.\n"
                + (result.stdout + result.stderr)
                .decode("utf-8", errors="replace")
                .strip()
            )
