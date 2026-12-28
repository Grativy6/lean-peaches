"""Tiny shared transport. Hash the answers in the original order even on reverse replays."""
from pathlib import Path
import sys,hashlib,json
from tempfile import TemporaryDirectory
here=Path(__file__).resolve().parent
desk=here.parent
sys.path.insert(0,str(desk/'quiet-line'))
from compare import send,sha,need,pack,visit
if not __debug__:raise SystemExit('Keep checks enabled')
sys.path.insert(0,str(desk/'one-step-away'))
from readers import check
import subprocess,os
def build(folder,source,level):
    exe=Path(folder)/(source.stem+'-'+str(level)+('.exe'if os.name=='nt'else''))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes','-C',f'opt-level={level}',source,'-o',exe],check=True,timeout=120)
    return exe
def emit(data,name):
    raw=(pack(data)+'\n').encode()
    file=here/'results'/name
    if '--seed'in sys.argv and not file.exists():
        file.parent.mkdir(exist_ok=True)
        with file.open('xb')as f:f.write(raw)
    if file.exists():need(json.loads(file.read_bytes())==data,'saved result changed '+name)
    elif '--check'in sys.argv:raise ValueError('missing record '+name)
    print(raw.decode('ascii').rstrip(),flush=True)
