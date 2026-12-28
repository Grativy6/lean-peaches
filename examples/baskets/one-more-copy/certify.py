"""Determine usable warning coverage and the exact cost of one test."""
import argparse,json,re
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,number,sources,prepare,replay,parse,programs
from check import request as direct
from verify import ROOT,common,digest,require

def from_sheet(raw,k):
    require(type(raw) is bytes and len(raw)<=262144,'Use up to 256 KiB')
    rows=[r.split('\t') for r in raw.decode('utf-8-sig').replace('\r\n','\n').removesuffix('\n').split('\n')]
    header,*data=rows
    require(header==['ID','Type'],'Use ID and Type separated by tabs. Real locks are outside this simulation.')
    require(len(data)<=320 and all(len(r)==2 for r in data),'Use at most 320 complete records')
    labels=[r[0] for r in data]
    require(len(set(labels))==len(labels) and all(x==x.strip() and 0<len(x)<=80 and
          not re.search(r'[\x00-\x1f\x7f-\x9f\u202a-\u202e\u2066-\u2069]',x) for x in labels),
          'Choose distinct, nonempty IDs without edge whitespace or controls')
    w=[number(r[1]) for r in data]
    require(all(v<=k+1 for v in w),'Invalid type')
    return w

def request(raw,types,alarm,rechecks,add):
    k=number(types)
    line=direct(k,number(alarm),number(rechecks),number(add),from_sheet(raw,k))
    parse(line)
    return line

def generate(line,tools,raw=None):
    k,z,p,a,w=parse(line)
    line=' '.join(line.split())
    if raw is not None:require(request(raw,str(k),str(z),str(p),str(a))==line,'Different input')
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py']
    for name in ('proof','common','lean','rocq','rust'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    meta={'format':'rarest/1',**result,'visible_source':None if raw is None else {'sha256':sha256(raw).hexdigest()},
          'required':k,'target':z,'recheck_cap':p,'addition_cap':a,'observations':w,
          'indexing':'Position 1 has the first lock bit. One fixes it. Value 0 means conflict, 1 through k are witness kinds and k+1 an extra.',
          'warning_bits':{'1':'locked conflict','2':'space short','4':'recheck limit short','8':'combined limit short'},
          'proved':'All multiplicities, reachability of 2, 7 and 9 and usable coverage. Each target has a minimum-cost interval and an equivalent test for every pair of caps. A feasible request includes a checked mask with the fewest rechecks under the caps.',
          'boundary':'Synthetic diagnostic coverage only. The proof does not certify that any real lock may change, that the source data is truthful or that a program is correct on all inputs.',
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    files['review.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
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
    src=parser.add_mutually_exclusive_group(required=True)
    src.add_argument('--tsv',type=Path,help='Synthetic ID and Type columns separated by tabs')
    src.add_argument('--case',help='Direct example, e.g. "test 4 7 1 2 0,0,1,5,5"')
    parser.add_argument('--types',help='Required kinds in the test')
    parser.add_argument('--target',choices=['2','7'],help='Warning to exercise')
    parser.add_argument('--rechecks',help='Upper limit for rechecks')
    parser.add_argument('--add',help='Upper limit for additions')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save to a new folder')
    dest.add_argument('--compare',type=Path,help='Regenerate independently before comparison')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    source=args.tsv;raw=None
    if source is None:
        require(args.target is args.types is args.rechecks is args.add is None,'Direct request already states the inputs')
        line=args.case;parse(line)
    else:
        with source.open('rb') as f:raw=f.read(262145)
        line=request(raw,args.types,args.target,args.rechecks,args.add)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(line,programs(d),raw)
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if source:require(digest(source)==sha256(raw).hexdigest(),'Source changed during replay')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    m=json.loads(files['review.json'])
    print('Rarest supplied kind',m['rare_id'],'copies',m['copies'])
    print('Cheapest recheck intervals',m['two'],m['seven'],'warning 9',m['nine'],'full coverage',m['full'])
    print('Test',m['target'],m['response'])
    print(m['boundary'])

if __name__=='__main__':main()
