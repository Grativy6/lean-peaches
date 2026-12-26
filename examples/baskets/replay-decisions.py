"""Compare seven recorded proposals with a single local fictional sheet and its A–C projection."""
from pathlib import Path
import json,sys,subprocess
from hashlib import sha256
CASES=[
 [
  "full",
  "one-shared-term",
  "profile",
  [
   "--visible-tsv"
  ]
 ],
 [
  "omit",
  "one-shared-term",
  "profile",
  [
   "--visible-tsv"
  ]
 ],
 [
  "complete",
  "which-quotes-matter",
  "copy",
  [
   "--visible-tsv",
   "--groups",
   "1,1,1,1",
   "--keep",
   "1,2,3"
  ]
 ],
 [
  "together",
  "first-lost-match",
  "review",
  [
   "--visible-tsv",
   "--groups",
   "1,1,1,1",
   "--keep",
   "1,2,3"
  ]
 ],
 [
  "separate",
  "first-lost-match",
  "review",
  [
   "--visible-tsv",
   "--groups",
   "1,1,1,2",
   "--keep",
   "1,2,3"
  ]
 ],
 [
  "one",
  "all-essential",
  "review",
  [
   "--tsv",
   "--cap",
   "1",
   "--order",
   "4,1,2,3"
  ]
 ],
 [
  "two",
  "all-essential",
  "review",
  [
   "--tsv",
   "--cap",
   "2",
   "--order",
   "4,1,2,3"
  ]
 ]
]
def run(base,folder,issue):
    sheet=base/'all-essential/visible.tsv'
    raw=sheet.read_bytes()
    trimmed=folder/'without-d.tsv'
    only=b''.join(line.rsplit(b'\t',1)[0]+b'\n' for line in raw.splitlines())
    if issue:
        with trimmed.open('xb') as out:out.write(only)
    if trimmed.read_bytes()!=only:raise ValueError('The A–C projection changed.')
    for name,project,kind,flags in CASES:
        dest=folder/name
        src=base/project
        path=trimmed if name=='omit' else sheet
        args=[sys.executable,'-B','certify.py',flags[0],path,*flags[1:],'--save' if issue else '--compare',dest]
        log=subprocess.run(args,cwd=src,capture_output=True,text=True,timeout=420)
        if log.returncode:raise RuntimeError(name+' '+log.stderr[-1100:])
        data=json.loads((dest/(kind+'.json')).read_bytes())
        if data['visible_source_sha256']!=sha256(path.read_bytes()).hexdigest():raise ValueError(name+' changed table')
        if not issue and 'manifest and both proof sources' not in log.stdout:raise ValueError(name+' comparison failed')
        print('PASS',name,project,('issued' if issue else 'recreated and compared'),flush=True)
        print('\n'.join(v for v in log.stdout.splitlines() if 'PASS Lean receipt' in v or 'PASS Rocq receipt' in v),flush=True)
if __name__=='__main__':
    run(Path(__file__).resolve().parent,Path(__file__).resolve().parent/'decision-receipts',False)
