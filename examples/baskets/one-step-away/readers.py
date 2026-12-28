"""Tiny shared transport. Hash the answers in the original order even on reverse replays."""
from pathlib import Path
import sys,hashlib,json
from tempfile import TemporaryDirectory
here=Path(__file__).resolve().parent
desk=here.parent
sys.path.insert(0,str(desk/'quiet-line'))
from compare import build,send,sha,need,pack,visit
if not __debug__:raise SystemExit('Keep checks enabled')
def check(exe,req,ans,probe):
    def mismatch(got):
        return next((i for i,(x,y) in enumerate(zip(ans,got,strict=True)) if x!=y),None)
    for backwards in (False,True):
        got=send(exe,req[::-1]if backwards else req)
        if backwards:got.reverse()
        pos=mismatch(got)
        if pos is not None:raise ValueError(('first disagreement',pos+1,req[pos],ans[pos],got[pos]))
        if probe is not None:
            got[probe]='changed'
            need(mismatch(got)==probe,'negative control missed')
def emit(data,name):
    raw=(pack(data)+'\n').encode()
    file=here/'results'/name
    if '--seed'in sys.argv and not file.exists():
        file.parent.mkdir(exist_ok=True)
        with file.open('xb')as f:f.write(raw)
    if file.exists():need(json.loads(file.read_bytes())==data,'saved result changed '+name)
    elif '--check'in sys.argv:raise ValueError('missing record '+name)
    print(raw.decode('ascii').rstrip(),flush=True)
