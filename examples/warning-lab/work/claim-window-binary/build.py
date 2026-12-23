"""Build the offline reader without running or fetching any external code."""
import json,sys
from pathlib import Path
root=Path(__file__).resolve().parent
data=json.loads((root/'observations.json').read_bytes())
s=(root/'viewer.html.in').read_text(encoding='utf8')
if len(data)!=128 or s.count('@@RECORDS@@')!=1:raise ValueError('input')
body=s.replace('@@RECORDS@@',json.dumps(data,separators=(',',':'))).encode()
out=root/'index.html'
if '--write' in sys.argv and not out.exists():
    with out.open('xb')as f:f.write(body)
if out.read_bytes()!=body:raise ValueError('page')
print('PASS exact regeneration',len(body),'bytes')
