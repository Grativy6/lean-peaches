"""Check repair capacity for labeled records with protected slots."""
import argparse,json,re
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from crosscheck import trial,number,sources,prepare,replay,parse,programs
from check import ask,build,names
from verify import ROOT,common,digest,require
from project import project,compare_projection

def from_sheet(raw,k):
    require(type(raw) is bytes and len(raw)<=262144,'Use up to 256 KiB')
    rows=[r.split('\t') for r in raw.decode('utf-8-sig').replace('\r\n','\n').removesuffix('\n').split('\n')]
    header,*data=rows
    require(header==['ID','Type','Locked'],'Use ID, Type and Locked separated by tabs')
    require(len(data)<=320 and all(len(r)==3 for r in data),'Use at most 320 complete records')
    labels=[r[0] for r in data]
    require(len(set(labels))==len(labels) and all(x==x.strip() and 0<len(x)<=80 and
          not re.search(r'[\x00-\x1f\x7f-\x9f\u202a-\u202e\u2066-\u2069]',x) for x in labels),
          'Choose distinct, nonempty IDs without edge whitespace or controls')
    w=[number(r[1]) for r in data]
    l=[number(r[2]) for r in data]
    require(all(v<=k+1 for v in w) and all(i<2 for i in l),'Invalid type or lock')
    return w,l

def request(raw,p,a,types=None,locks=None):
    if types is not None:
        require(locks is None,'The record file already specifies the locks')
        k=number(types);w,l=from_sheet(raw,k)
        source={'mode':'records'}
    else:
        info=project(raw);k=len(info['obligations']);w=info['kinds']
        require(isinstance(locks,str) and (locks=='-' or re.fullmatch('[01]+',locks)),'State a lock bit for every match row')
        l=list(map(int,locks)) if locks!='-' else []
        require(len(l)==len(w),'One lock bit per match row')
        source={'mode':'matches','projection':info}
    line=ask(k,number(p),number(a),w,l)
    parse(line)
    return line,source

def generate(line,tools,raw=None,origin=None,prior=None):
    k,p,a,w,l=parse(line)
    line=' '.join(line.split())
    require((raw is None)==(origin is None),'Raw file and mode must travel together')
    if raw is not None:
        args={'types':str(k)} if origin=='records' else {'locks':line.split()[-1]}
        req,source=request(raw,str(p),str(a),**args)
        require(req==line and source['mode']==origin,'Different input')
        source['sha256']=sha256(raw).hexdigest()
        if origin=='matches':
            require(prior is not None,'Missing prior reader')
            source['previous_report']=compare_projection(source['projection'],prior)
    else:source=None
    result=trial(tools,line)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py','project.py']
    for name in ('proof','common','lean','rocq','rust'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    meta={'format':'slot-repair/1',**result,'visible_source':source,
          'required':k,'recheck_limit':p,'addition_limit':a,'observations':w,'locks':l,
          'indexing':'A type of 0 conflicts, 1 through k are required, k+1 is a compatible extra. A 1 in the lock mask preserves that position. Record numbers start at 1 in the report and at 0 inside the proof arrays.',
          'warning_bits':{'1':'locked conflict','2':'space short','4':'recheck limit short','8':'combined limit short'},
          'proved':'Exact feasibility for all budget pairs, specific conflicts and absent kinds. For compatible locks the complete optimal tradeoff is checked. When the budgets suffice the proposed assignment has minimum total and minimizes revisits under the submitted addition limit.',
          'boundary':'A plan specifies which kinds would fit if supported by independent evidence. It neither supplies a correction nor gives permission. Input mapping, source truth, actual costs and whether any new evidence exists require separate review.',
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
    src.add_argument('--tsv',type=Path,help='Tab-separated ID, Type and Locked columns')
    src.add_argument('--matches',type=Path,help='A Show me the rows file with Line and Match data')
    src.add_argument('--case',help='Direct audit, e.g. "audit 4 1 1 1,1,2,0 1100"')
    parser.add_argument('--types',help='Required types for --tsv')
    parser.add_argument('--locks',help='One bit per Match in --matches. Use a dash if there are none.')
    parser.add_argument('--rechecks',help='Maximum original positions changed')
    parser.add_argument('--add',help='Maximum additional records')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save to a new folder')
    dest.add_argument('--compare',type=Path,help='Regenerate independently before comparison')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    source=args.tsv or args.matches
    raw=None;mode=None
    if source is None:
        require(args.types is args.rechecks is args.add is args.locks is None,'Direct request already states the inputs')
        line=args.case;parse(line)
    else:
        require(args.rechecks is not None and args.add is not None,'Supply both budgets')
        if args.tsv:require(args.types is not None and args.locks is None,'Use --types with the record sheet')
        else:require(args.types is None and args.locks is not None,'Use --locks with match data')
        with source.open('rb') as f:raw=f.read(262145)
        line,metadata=request(raw,args.rechecks,args.add,args.types,args.locks)
        mode=metadata['mode']
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        prior=build(d,3,'rows') if mode=='matches' else None
        files,rows=generate(line,programs(d),raw,mode,prior)
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if source:require(digest(source)==sha256(raw).hexdigest(),'Source changed during replay')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    m=json.loads(files['review.json'])
    print('Warnings',m['score'],[v for i,v in m['warning_bits'].items() if int(i)&m['score']])
    if m['locked']:print('No feasible plan while these positions stay locked',m['locked'])
    else:
        print('Least total',m['total'],'with additions from',m['min_new'],'through',m['max_new'])
        if 'plan' in m:print('One conditional plan',names(m['plan']))
    print(m['boundary'])

if __name__=='__main__':main()
