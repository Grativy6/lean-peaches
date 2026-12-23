"""Regenerate the local reader and its precision controls with exact integer arithmetic."""
import certificates as proof
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parent
proof.check()
data=proof.inputs()[6]
def score(row,k):
    return (row[0]+row[1+k%9]+row[10+k%5]+row[15+k%7]+row[22+k%11])%proof.C
low=[(i,j) for i,r in enumerate(data) for j in range(3465) if score(r,j)%2**19==0]
assert low==[(6,25)] and all(score(r,k)!=0 for r in data for k in range(3465))
print('PASS sole zero low-19-bit reading',low)
numbers=dict(seeds=[r%1024 for r in proof.S],rows=data)
html=(ROOT/'viewer.html.in').read_text(encoding='utf8')
assert html.count('@@DATA@@')==1
page=html.replace('@@DATA@@',json.dumps(numbers,separators=(',',':'))).encode()
out=ROOT/'index.html'
if '--check' not in sys.argv and not out.exists():
    with out.open('xb') as file:file.write(page)
if out.read_bytes()!=page:raise ValueError('Changed viewer')
print('PASS regenerated',len(page),'bytes')
