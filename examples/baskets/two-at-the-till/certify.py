"""Bind a schedule, bill and named pair to the checked answer."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and 0<len(raw)<=80,'Use 1 through 80 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    require(len(lines)==3 and lines[0].startswith('lines,') and lines[1].startswith('total,')
            and lines[2].startswith('pair,') and lines[2].count(',')==2,'Use lines, total and pair in order')
    k,t,a,b=parse('pair '+lines[0][6:]+' '+lines[1][6:]+' '+lines[2][5:].replace(',',' '))
    return f'pair {k} {t} {a} {b}'

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','till.rs']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'two-at-the-till/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'The consecutive rates descend from k to one. Zero means yes, one means no. Pay the base for yes or double it for no. The two supplied weights a<b are unique.',
            'premise':'All independent binary reply vectors are possible before the total. The observer knows this total and can condition on the two named replies.',
            'checks':'Solo and duo mean every one- or two-line pattern can occur somewhere. Each cell specifies p on a and q on b. Full lists of compatible vectors, counts and position masks are checked. A question mark means both values occur in the cell.',
            'boundary':'Conditional possibilities under the model. No actual private reply, authenticity, likelihood or regulatory conclusion is established.',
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
    parser.add_argument('counts',type=Path,help='Three lines. Use lines,K then total,T then pair,A,B.')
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
    print('Every single reply possible',m['solo'],'Every pair possible',m['duo'])
    for c in m['cells']:print('Observed',c['p'],c['q'],'histories',c['count'],'marks',c['marks'])
    print(m['boundary'])

if __name__=='__main__':main()
