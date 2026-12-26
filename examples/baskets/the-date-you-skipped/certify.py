"""Generate and check a receipt for one reference run and a declared list of rivals."""
import argparse
import json
import re
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from check import build
from crosscheck import prepare,replay,trials,sources
from verify import ROOT,common,digest,require

def parse(line):
    words=line.split()
    require(2<=len(words)<=4098,'Give a ring size, a reference and up to 4096 alternatives.')
    require(re.fullmatch('[1-9][0-9]?',words[0]) and 3<=int(words[0])<=64,'Use 3 to 64 receipts.')
    times=len(words[1].partition(':')[2])
    require(2<=times<=128,'Use 2 to 128 dates.')
    for item in words[1:]:
        require(re.fullmatch('[1-9][0-9]?:[01]+',item),'Each record needs a positive index and a binary turn word.')
        i,bits=item.split(':')
        require(int(i)<=int(words[0]) and len(bits)==times,'Index or turn length out of range.')
    return ' '.join(words)

def generate(line,exes):
    request=parse(line)
    rows=trials(exes,[request])
    answer=rows[0][1]
    status=answer.split()[0]
    note={
      'trap':'Every proper view has a different-index explanation. The full view has none.',
      'full':'One admitted rival fits the entire record.',
      'gap':'Even a view missing just one date can rule out every listed rival.'
    }[status]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','rust/ledger.rs']
    for folder in ['common','lean','rocq']:
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/folder).rglob('*') if p.is_file())
    meta={'format':'rival-review/1','request':request,'result':answer,'meaning':note,
          'limits':'Only this reference and the declared menu. The receipt contains every submitted word.',
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    files['panel.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
    return files,rows

def compare(folder,files):
    for name,b in files.items():
        require((folder/name).read_bytes()==b,'Different request, proof or kit at '+name)

def export(folder,files):
    folder.mkdir(exist_ok=False)
    for name,b in files.items():
        with (folder/name).open('xb') as out:out.write(b)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('menu',help='for example "5 1:111 2:100 2:010 2:001"')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Write the full menu, proofs and manifest into a new folder')
    dest.add_argument('--compare',type=Path,help='Check the saved result against the menu you supply separately')
    args=parser.parse_args()
    parse(args.menu)
    if args.save:require(not args.save.exists(),'Choose a new output directory.')
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(args.menu,[build(d,opt) for opt in (0,3)])
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if args.save:export(args.save,files)
        if args.compare:print('PASS proof sources and manifest match the supplied menu.')
    receipt=json.loads(files['panel.json'])
    print(receipt['result'])
    print(receipt['meaning'])
    print(receipt['limits'])

if __name__=='__main__':main()
