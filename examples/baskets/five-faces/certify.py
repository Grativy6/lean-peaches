"""Bind eight distinct histories, all working triples and any completion to one input."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and 0<len(raw)<=81,'Use 1 through 81 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    require(len(lines)==9 and lines[0]=='answers','Use the header answers and eight rows of seven bits.')
    line='audit '+','.join(lines[1:])
    parse(line)
    return line

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','queries.rs']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'five-faces/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'Columns descend from question 7 to question 1. The rows in the proofs are sorted. The request records input order.',
            'premise':'Exactly eight distinct seven-bit rows. A fitting table is closed under complement and has all four outcomes for every pair.',
            'checks':'Edges give 2 of each answer pair. Faces give 1 of every answer triple. On a fitting table the designated triple supplies a parity column. Exactly this column and its complement give distance four on every non-opposite pair among complementary completions.',
            'boundary':'The proof is about the displayed rows. Sorting, input extraction, the source of the records and permission to inspect them remain separate. The extra bit is derived.',
            'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
            'kit_sha256':{name:digest(ROOT/name) for name in sorted(set(base))}}
    files['review.json']=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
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
    parser.add_argument('table',type=Path,help='A header answers and eight lines of seven binary replies.')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save to a new folder')
    dest.add_argument('--compare',type=Path,help='Regenerate independently before comparison')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    with args.table.open('rb') as f:raw=f.read(82)
    request(raw)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(raw,programs(d))
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        require(digest(args.table)==sha256(raw).hexdigest(),'Table changed during replay')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    m=json.loads(files['review.json'])
    print('Input',m['request'])
    print('Decision',m['status'])
    print('Complementary',m['mirrored'],'All pairs open',m['open'])
    print('Balanced pairs',*m['edges'])
    print('Distinguishing triples',*m['faces'])
    if m['status']=='fits':print('Parity on',m['small'],'in sorted order',m['parity'])
    print(m['boundary'])

if __name__=='__main__':main()
