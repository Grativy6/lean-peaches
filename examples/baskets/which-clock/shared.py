"""The current clock experiments use the neighboring original sources and LF bytes."""
from pathlib import Path
import hashlib,json
here=Path(__file__).resolve().parent
kit=here.parent
folders=dict(enumerate('price-of-time which-eight clock-faces seven-changes all-four one-faded fifty-two third-observer'.split(),88))
def read(p):return json.loads(p.read_bytes())
def need(c,v):
    if not c:raise ValueError(v)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pack(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True)
if not __debug__:raise SystemExit('Keep checks enabled.')
