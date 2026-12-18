"""Fill the single-file offline example using disposable, Lean-evaluated cases."""
from pathlib import Path
import json

here=Path(__file__).resolve().parent
rows=json.loads((here/"cases.json").read_bytes())
if len(rows)!=17:
    raise ValueError("Expected seventeen fictional choices")
tmpl=(here/"studio.html.in").read_text(encoding="utf-8")
if tmpl.count("@@CASES@@")!=1:
    raise ValueError("Expected one data slot")
data=json.dumps(rows,separators=(',',':'),sort_keys=True).replace("<","\\u003c")
page=tmpl.replace("@@CASES@@",data).encode()
out=here/"index.html"
if out.exists():
    if out.read_bytes()!=page:
        raise ValueError("Existing page differs. Build in a fresh copy.")
else:
    with out.open("xb") as f:
        f.write(page)
print("Offline page matches the Lean example data.",len(page),"bytes")
