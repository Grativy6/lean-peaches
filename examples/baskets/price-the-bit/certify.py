"""Bind a two-height report to the checked answer."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and 0<len(raw)<=80,'Use 1 through 80 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    require(len(lines)==2 and lines[0].startswith('high,') and lines[1].startswith('next,'),
            'Expected high, then next')
    h,j=parse('read '+lines[0][5:]+' '+lines[1][5:])
    return f'read {h} {j}'

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','reader.rs','recover.py']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'cost-of-a-bit/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'H is the highest slip count, J the second-highest distinct count, with J=0 if absent. The scale counts smallest cards.',
            'premise':'A compatible explanation is any legal office with those two heights. The clerk can compare their multiplicities exactly.',
            'checks':'The candidate set is exact under the profile equations. A true sx selects x, true ty selects y. A zero is a disabled slot. Only when both slots are enabled does the multiplicity question select between them.',
            'boundary':'The actual counts, claim of completeness, identities and delivery are unverified. This receipt does not guarantee a stock order, certify the CSV parser or prove the entire executable.',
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
    parser.add_argument('counts',type=Path,help='Two lines. Use high,H and next,J.')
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
    print('Scales',*[m[k] for k in ['x','y'] if m[k]])
    if m['status']=='ask':print('Same number of copies?', 'yes',m['yes'],'no',m['no'])
    print(m['boundary'])

if __name__=='__main__':main()
