"""Regenerate a fixed-read receipt from binary words grouped by total."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs,read_line
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and len(raw)<=4096,'Provide up to 4096 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    require(3<=len(lines)<=9 and lines[0].startswith('width,') and lines[1].startswith('read,') and
            all(s.startswith('words,') for s in lines[2:]),'Use width, read and one words row per total')
    b,k=lines[0][6:],lines[1][5:]
    require(b.isdigit() and k.isdigit() and all(set(s[6:])<=set('01,-') for s in lines[2:]),'Binary entries only')
    line=f'read {b} {k} '+';'.join(s[6:] for s in lines[2:])
    return read_line(*parse(line))

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','read.rs']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'one-past/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'Groups and page numbers start at zero. The first k bits are the observed header. Pairs are unordered and within one total.',
            'premise':'The submitted codebook lists a full word for every page. The header must determine the group and the word must recover the page.',
            'checks':'Sharp header demand and pair count. For valid matrices, confirm the individually observed pairs per group. Otherwise give a direct conflict.',
            'boundary':'Only the declared observations are assessed. A pair count is not a frequency, a guarantee about other observations or a statement about user behavior.',
            'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
            'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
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
    parser.add_argument('counts',type=Path,help='Width, read and one words row per group')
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
    print('Headers needed',m['need'],'available',m['available'])
    if m['status']=='audit':
        print('Pairs separated',m['actual'],'of',m['pairs'],'minimum',m['minimum'])
        print('Headers used',m['used'],'by-group losses',m['profile'])
    else:
        print('Conflict',m['status'],'groups i,j then pages x,y',m['clash'])
        print('Another arrangement fits?',m['fits'])
    print(m['boundary'])

if __name__=='__main__':main()
