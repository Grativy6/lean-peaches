"""Bind a two-row frequency receipt to the checked answer."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs,read
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and 0<len(raw)<=512,'Use 1 through 512 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    require(len(lines)==2 and lines[0].startswith('first,') and lines[1].startswith('second,'),
            'Expected first, then second')
    cmd='read '+lines[0][6:]+' '+lines[1][7:]
    return read(*parse(cmd))

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','clerk.rs','recover.py']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'two-frequency-tables/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'First and second rows count appearances per drawer. M counts smallest cards. The lengths of even and odd chains are twice their factors less two and one, respectively.',
            'premise':'All eligible chains, one appearance count per included drawer, repeated values retained. The second collection covers only drawers absent from every smallest card.',
            'checks':'A success proves existence and uniqueness up to factor order under the profile equations. A refusal proves that no eligible manual produces these two bags. It does not verify a diagnostic message.',
            'boundary':'Unverified physical completeness and origin. The reduction of cards to equations is a hand argument with computational checks here. The proofs do not verify Rust, CSV parsing or the storage medium.',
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
    parser.add_argument('counts',type=Path,help='Two rows of counts. Use - for an empty bag.')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save to a new folder')
    dest.add_argument('--compare',type=Path,help='Regenerate independently before comparison')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    with args.counts.open('rb') as f:raw=f.read(4097)
    request(raw)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(raw,programs(d))
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        require(digest(args.counts)==sha256(raw).hexdigest(),'Counts changed during replay')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    m=json.loads(files['review.json'])
    print('Input',m['request'])
    print('Decision',m['status'])
    if m['status']=='accepted':
        print('Manual',m['shape'],'M',m['m'],'drawers',m['n'],'allowance',m['k'])
    else: print('First issue in the Rust reader',m['detail'])
    print(m['boundary'])

if __name__=='__main__':main()
