"""Embed the checked tables in a single offline document."""
from pathlib import Path
import sys,json
root=Path(__file__).resolve().parent
body=(root/'viewer.html.in').read_text(encoding='utf-8')
for key,table,size in [('CENSUS','census',2047),('DISCS','discriminants',255),('DATA','positions',748)]:
    rows=[list(map(int,t.split())) for t in (root/(table+'.txt')).read_text().splitlines()]
    if len(rows)!=size:raise ValueError(key)
    body=body.replace('__'+key+'__',json.dumps(rows,separators=(',',':')))
file=root/'index.html'
if '--write' in sys.argv:
    with file.open('x',encoding='utf-8',newline='\n') as f:f.write(body)
if file.read_text(encoding='utf-8')!=body:raise ValueError('Reader/table mismatch')
print("PASS all displays match source tables")
