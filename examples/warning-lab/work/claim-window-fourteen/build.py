"""Reproduce the local reader and check all pivots from the supplied exact witnesses."""
import json,sys
from certificates import ROOT,S,L,V,data
data()
proof={"ends":[s%8192 for s in S],"codes":L}
template=(ROOT/'viewer.html.in').read_text(encoding='utf8')
if template.count('@@DATA@@')!=1:raise ValueError("Unrecognized template")
page=template.replace('@@DATA@@',json.dumps(proof,separators=(',',':'))).encode()
out=ROOT/'index.html'
if '--write' in sys.argv and not out.exists():
    with out.open('xb') as f:f.write(page)
if out.read_bytes()!=page:raise ValueError("Page differs")
print("PASS page and arithmetic",len(page),"HTML bytes")
