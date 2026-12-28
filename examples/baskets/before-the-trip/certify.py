"""Bind an invoice wire message to its declared check timing and both distance profiles."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and 0<len(raw)<=32,'Use 1 through 32 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    require(len(lines)==2 and lines[0]=='mode,wire' and lines[1].count(',')==1,
        'Use the header mode,wire and one row with a timing name and the exact bits.')
    line='read '+lines[1].replace(',',' ')
    parse(line)
    return line

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','trip.rs']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'before-the-trip/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'Seven answers in rate order 7 down to 1. Any eighth check appears last. Distance entries follow price order A to H, ascending seven-bit strings.',
            'premise':'The eight possible orders at 42 are exhaustive under the model. In before mode the sender included the last bit. In after mode the receiver derives it from the damaged answers. Plain mode ignores it.',
            'checks':'Wire counts compare to what would have been sent. Distances compare to what the reader used. Zero means hold and 1 to 8 select A through H under a single-error assumption.',
            'boundary':'This calculation uses declared timing. It cannot establish when any bit was created, the number of changes, or whether the nearest order was the original.',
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
    parser.add_argument('table',type=Path,help='Header mode,wire then one line, such as before,01101100.')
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
    print('Inspected',m['used'])
    print('Physical distances A to H',m['wire'])
    print('Reader distances A to H',m['distances'])
    print('Single-error decision','HOLD' if m['verdict']==0 else 'ABCDEFGH'[m['verdict']-1])
    print(m['boundary'])

if __name__=='__main__':main()
