"""Embed the measured prefix summaries and confirm the resulting reader."""
from pathlib import Path
import sys,json
root=Path(__file__).resolve().parent
data=json.loads((root/'runs.json').read_bytes())
if [x['i'] for x in data]!=list(range(16)):raise ValueError("coverage")
body=(root/'viewer.html.in').read_text(encoding='utf-8').replace('__RUNS__',json.dumps(data,separators=(',',':')))
file=root/'index.html'
if '--write' in sys.argv:
    with file.open('x',encoding='utf-8',newline='\n') as out:out.write(body)
if file.read_text(encoding='utf-8')!=body:raise ValueError('display mismatch')
print("PASS compiled page with verified binary run data")
