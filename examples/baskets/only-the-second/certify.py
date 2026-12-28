"""Bind a stock request to the checked answer."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs,packet
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and 0<len(raw)<=512,'Use 1 through 512 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    require(len(lines)==2 and lines[0].startswith('stock,') and lines[1].startswith('slips,'),
            'Expected stock, then slips')
    cmd='quote '+lines[0][6:]+' '+lines[1][6:]
    return packet(*parse(cmd))

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','stock.rs','recover.py']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'one-stock-envelope/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'One spare per drawer. M counts the smallest cards. The input is stock and one appearance count for each drawer absent from all those cards.',
            'premise':'All possible offices under the odd-chain equations and all product-compatible even factors. No total drawer count given.',
            'checks':'A success proves a compatible office, the highest two distinct counts and their frequencies, gcd, two readings of M, odd factors and lengths, maximum number of drawers and whether stock covers every admissible case. A negative proves no compatible office.',
            'boundary':'No check of household or branch identities, actual inventory, complete receipt of slips, reason for rejection, the program implementation or the truth of an observed count.',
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
    parser.add_argument('counts',type=Path,help='Two lines. Use stock,N and slips,...')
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
        print('Odd chains',m['odd'],'M',m['m'],'cap',m['cap'],'enough',m['ready'])
    else: print('First issue in the Rust reader',m['detail'])
    print(m['boundary'])

if __name__=='__main__':main()
