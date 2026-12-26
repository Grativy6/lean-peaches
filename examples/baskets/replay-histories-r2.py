"""Compare six case files against one chosen synthetic price sheet."""
from pathlib import Path
import sys,subprocess,json
from hashlib import sha256
CASES=[
 [
  "late",
  "in-time",
  [
   "--tsv",
   "--cap",
   "1",
   "--order",
   "4,3,5,1,2",
   "--tickets",
   "1,2,4,0,0"
  ]
 ],
 [
  "finish",
  "in-time",
  [
   "--tsv",
   "--cap",
   "1",
   "--order",
   "4,3,5,1,2",
   "--tickets",
   "1,2,3,0,0"
  ]
 ],
 [
  "wait",
  "in-time",
  [
   "--tsv",
   "--cap",
   "1",
   "--order",
   "4,5,3,1,2",
   "--tickets",
   "1,2,4,0,0"
  ]
 ],
 [
  "fixed",
  "how-many-orders",
  [
   "--tsv",
   "--cap",
   "1",
   "--omit",
   "4,5",
   "--pick",
   "11"
  ]
 ],
 [
  "pair",
  "missing-factors",
  [
   "--tsv",
   "--cap",
   "1",
   "--omit",
   "4,5",
   "--swap",
   "1"
  ]
 ],
 [
  "all",
  "log-without-order-r2",
  [
   "--tsv",
   "--cap",
   "1",
   "--keep",
   "1,2,3",
   "--pick",
   "9"
  ]
 ]
]
def run(base,folder,issue):
    sheet=base/'log-without-order-r2/visible.tsv'
    for name,project,flags in CASES:
        new=project=='in-time'
        dest=folder/name if new else base/project/'examples/demo'
        src=base/project
        path=sheet
        args=[sys.executable,'-B','certify.py',flags[0],path,*flags[1:],'--save' if issue and new else '--compare',dest]
        log=subprocess.run(args,cwd=src,capture_output=True,text=True,timeout=420)
        if log.returncode:raise RuntimeError(name+' '+log.stderr[-1100:])
        data=json.loads((dest/'review.json').read_bytes())
        if data['visible_source_sha256']!=sha256(path.read_bytes()).hexdigest():raise ValueError(name+' changed table')
        if not (issue and new) and 'manifest and both proof sources' not in log.stdout:raise ValueError(name+' comparison failed')
        print('PASS',name,project,'bound to sheet',flush=True)
        print('\n'.join(v for v in log.stdout.splitlines() if 'PASS Lean receipt' in v or 'PASS Rocq receipt' in v),flush=True)
if __name__=='__main__':
    run(Path(__file__).resolve().parent,Path(__file__).resolve().parent/'history-receipts',False)
