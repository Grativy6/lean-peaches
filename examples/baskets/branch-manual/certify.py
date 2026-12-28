"""Regenerate a branch comparison from your own ordered chain lengths."""
import argparse,json
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,sources,prepare,replay,parse,programs,query
from verify import ROOT,common,digest,require

def request(raw):
    require(type(raw) is bytes and len(raw)<=4096,'Provide up to 4096 bytes')
    lines=raw.decode('ascii').replace('\r\n','\n').removesuffix('\n').split('\n')
    names=['allowance','site-a','site-b']
    require(len(lines)==3 and all(s.startswith(name+',') for s,name in zip(lines,names)),
            'Use allowance, site-a and site-b as row labels')
    fields=[s.split(',',1)[1] for s in lines]
    require(all(x and all(c in '0123456789,' for c in x) for x in fields),'Unsigned CSV entries')
    return query(*parse('compare '+' '.join(fields)))

def generate(raw,tools):
    line=request(raw)
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','drawers.rs','manual_counts.py','recover.py']
    for name in ('proof','common','lean','rocq'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    report={'format':'two-pencils/1',**result,
            'input_sha256':sha256(raw).hexdigest(),
            'units':'The site rows are ordered path sizes. Manual indices start at zero. The forward map lists one-based destinations in A drawer order. The formal address map is zero-based.',
            'premise':'Already reduced contiguous chains of length at least two, every consecutive pair inside a chain lit, all compatible cards of at most k blanks, total size 2k+1.',
            'checks':'Complete partition grid, counts, minimum index width, eligibility, sorted keys or a refusal. Matching pairs also prove transfer in both directions for every card.',
            'boundary':'Unequal keys prove different chain multisets. That every relabeling of full card stacks preserves those multisets uses a separate hand argument. The index order, histograms and source parsing are computational.',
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
    parser.add_argument('counts',type=Path,help='Allowance and ordered lengths of the two sites')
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
    print('Layouts',m['plans'],'manuals',m['classes'],'bits',m['bits'])
    print('Decision',m['status'])
    if m['status']=='same':print('Drawer destinations from A to B',m['forward'])
    if m['status']=='different':print('First different length',m['length'],'occurs',m['left'],'and',m['right'],'times')
    if m['status']=='one-odd':print('A site fails eligibility. Odd block counts',*[s['odd'] for s in m['sites']])
    print(m['boundary'])

if __name__=='__main__':main()
