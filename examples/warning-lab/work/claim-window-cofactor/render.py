"""Assemble a standalone page. Refuse to overwrite a different file."""
import json
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
def make():
    data=json.loads((here/'cells.json').read_bytes())
    data["links"]=json.loads((here/"links.json").read_bytes())
    raw=json.dumps(data,separators=(',',':'))
    if '<' in raw:raise ValueError('unexpected data')
    return (here/'reader.in').read_text().replace('__DATA__',raw).encode()
if __name__=='__main__':
    page=make()
    path=Path(sys.argv[1]) if len(sys.argv)>1 else here/'index.html'
    if not path.is_file():
        with path.open('xb') as f:f.write(page)
    if path.read_bytes()!=page:raise ValueError("different page")
    print("PASS",path.name,len(page))
