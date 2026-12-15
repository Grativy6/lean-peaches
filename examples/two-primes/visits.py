"""Emit the answering party's view of the two scheduled visits at 108."""
from collections import defaultdict
import json

from asking import signs
from third import board


def sender_view():
    raw = defaultdict(list)
    for state in board(108)["states"]:
        raw[state["reading"]].append(state)
    result = []
    for options in raw.values():
        choices = {signs(s["answers"]["aligned"]) for s in options}
        blue = choices == {(True, False, False), (False, False, True)}
        held_id = options[0]["id"] if len(options) == 1 else None

        def ask(extra):
            if held_id is not None and held_id not in extra:
                return "quiet"
            return "p7" if blue else "green"

        first, second = ask({"d2", "d30"}), ask({"d8", "d43"})
        for x in options:
            a = x["answers"]
            reading = "".join("+" if s else "-" for s in signs(a["aligned"]))
            result.append({"id": x["id"], "reading": reading, "answers": {
                "first": first, "second": second, "source": a["source"], "desk": x["reading"]}})
    return {"questions": ["first", "second", "source", "desk"], "states": result,
            "subjects": {"first": "First scheduled request or silence",
                         "second": "Second scheduled request or silence",
                         "source": "Which source made the observations?",
                         "desk": "Which original reading?"}}


if __name__ == "__main__":
    print(json.dumps(sender_view(), indent=2))
