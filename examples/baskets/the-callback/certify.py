"""Check and preserve a complete response plan for an eight-bit order."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and 0<len(raw)<=32,'Use 1 through 32 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    require(len(lines)==2 and lines[0]=='wire','Use the header wire and one row of eight binary digits.')
    line='read '+lines[1]
    parse(line)
    return line

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','call.rs']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'the-callback/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'Seven answers in rate order 7 down to 1 followed by K. Order A to H follows the ascending seven-bit strings. Reply bits follow the given question order.',
            'premise':'One of the eight orders at price 42 was sent with K. At most two different positions changed. Any requested new answer is reliable.',
            'checks':'The list names every candidate under that model. Each row of answers is aligned with one origin and its alternative two-bit label in decimal. An empty list means no compatible origin.',
            'boundary':'A choice of callback is a calculation, not proof of an actual reply. The input cannot establish its provenance, the fault bound or permission to ask.',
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
    parser.add_argument('table',type=Path,help='Header wire and eight bits, such as 01101100.')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save to a new folder')
    dest.add_argument('--compare',type=Path,help='Regenerate independently before comparison')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    with args.table.open('rb') as f:raw=f.read(33)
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
    print('Candidates',m['origins'])
    print('Confirm lines',m['lines'])
    print('Expected replies',m['answers'],'fixed labels',m['labels'])
    print(m['boundary'])

if __name__=='__main__':main()
