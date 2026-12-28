"""Bind a cap and total to the checked answer."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and 0<len(raw)<=80,'Use 1 through 80 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    require(len(lines)==2 and lines[0].startswith('cap,') and lines[1].startswith('total,'),
            'Expected cap, then total')
    b,x=parse('bill '+lines[0][4:]+' '+lines[1][6:])
    return f'bill {b} {x}'

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','receipt.rs']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'all-callbacks/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'One independent branch per distinct tied height report. One unit per possible smallest card. A zero reply selects the lower charge. A one doubles it.',
            'premise':'H at most the cap. Families in reverse index order, largest weight first. No fixed answers or outside constraints.',
            'checks':'The full ledger, unique rows, two fixed widths, interval and feasibility are proved. For possible bills the path is one verified example. The computed_ways field is a tested calculation. The 512/42 case also has a separate general-library theorem.',
            'boundary':'A compatible invoice does not show who answered, whether the claimed calls took place, or what was actually paid. It does not certify the file parser or Rust implementation.',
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
    parser.add_argument('counts',type=Path,help='Two lines. Use cap,B and total,X.')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save to a new folder')
    dest.add_argument('--compare',type=Path,help='Regenerate independently before comparison')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    with args.counts.open('rb') as f:raw=f.read(81)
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
    print('Callbacks',m['n'],'Range',m['w'],m['hi'],'Total bits',m['bits'])
    if m['ok']:print('One witness',m['path'])
    print('Computed histories',m['computed_ways'])
    print(m['boundary'])

if __name__=='__main__':main()
