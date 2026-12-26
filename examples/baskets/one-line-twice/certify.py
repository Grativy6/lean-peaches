"""Count indispensable rules, find duplicate histories and exhibit a redundant proposal."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from crosscheck import trial,number,sources,prepare,replay,parse,programs
from check import ask
from itertools import combinations
from verify import ROOT,common,digest,require

def cents(x):
    require(re.fullmatch(r'(?:0|[1-9][0-9]{0,8})(?:\.[0-9]{1,2})?',x),
            'Expected a nonnegative amount with at most 9 whole digits and 2 decimals')
    a,_,b=x.partition('.')
    return int(a)*100+int(b.ljust(2,'0'))

def grid(raw):
    require(len(raw)<=262144,'Table too large')
    text=raw.decode('utf-8-sig').replace('\r\n','\n').removesuffix('\n')
    rows=[r.split('\t') for r in text.split('\n')]
    headers=rows[0]
    require(1<=len(rows)<=6,'Use at most 5 complete visible item rows')
    require(3<=len(headers)<=8 and headers[:2]==['Line','Invoice'],
            'Expected Line, Invoice and 1 to 6 named quote columns separated by tabs')
    require(all(len(row)==len(headers) for row in rows),'Missing or extra cell')
    for labels in [headers,[r[0] for r in rows[1:]]]:
        require(all(x==x.strip() and 0<len(x)<=80 and not re.search(r'[\x00-\x1f\x7f]',x)
                    for x in labels) and len(labels)==len(set(labels)),
                'Labels must be distinct and nonempty, without edge whitespace or controls')
    values=[[cents(x) for x in r[1:]] for r in rows[1:]]
    masks=[''.join('0' if row[0]==row[j] else '1' for row in values) or '-'
           for j in range(1,len(headers)-1)]
    require('1' not in masks[0],'Quote 1 must match every item on its own sheet')
    return len(values),masks[1:],headers[2:]

def request(raw,cap):
    t,words,_=grid(raw);k=number(cap)
    require(k<=17,'Item cap at most 17')
    tests=sorted((sum(1<<x for x in g),g) for g in combinations(range(t),min(t,k)))
    require(len(tests)<=6,'Use up to six full selections in a paired receipt')
    d=[sum(1<<i for i,w in enumerate(words) if all(w[x]=='0' for x in g)) for _,g in tests]
    req=ask('audit',len(words),d)
    parse(req)
    return req

def generate(line,raw,tools,choice=None,cap=None):
    m,d=parse(line)
    line=' '.join(line.split())
    if raw is not None:require(request(raw,cap)==line,'Different input sheet')
    else:require(cap is None,'The cap requires a sheet')
    result=trial(tools,line,choice)
    rows=[result]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py']
    for name in ('proof','common','lean','rocq','rust'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    meta={'format':'overcount/1',**result,
          'visible_source':None if raw is None else {'sha256':sha256(raw).hexdigest(),'cap':number(cap)},
          'rivals':m,'row_masks':d,
          'indexing':'Masks put the first rival at bit zero. Paths name rivals from 1, excluding the broad quote. Selection IDs start at zero. Full item selections follow increasing item masks.',
          'decision':'exact product' if result['total']==result['distinct'] else 'overcount',
          'proved':'Product, distinct minimal groups, per-group multiplicities, disjoint assignment, repeat and surplus arithmetic. The recorded path numbers, choices and named sets agree. Every highlighted pair has distinct numbers and the specified containment.',
          'boundary':'The proof starts from row masks. Price interpretation, label identity and conversion to masks require separate inspection. Selecting the first representative of a group is a reader convention.',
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
    src.add_argument('--tsv',type=Path,help='Visible price sheet, broad quote first')
    src.add_argument('--case',help='Direct row masks, e.g. "audit 5 19 12 22 24"')
    parser.add_argument('--cap',help='With TSV, maximum selected item count')
    parser.add_argument('--id',help='Optional zero-based selection number to include')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save sources to a new folder')
    dest.add_argument('--compare',type=Path,help='Check against saved sources using separately supplied inputs')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    raw=None
    if args.tsv is not None:
        with args.tsv.open('rb') as f:raw=f.read(262145)
        line=request(raw,args.cap)
    else:
        require(args.cap is None,'A direct request already specifies the rows.')
        line=args.case
        parse(line)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(line,raw,programs(d),args.id,args.cap)
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if raw is not None:require(digest(args.tsv)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    m=json.loads(files['review.json'])
    print('STATUS',m['decision'])
    print('Total',m['total'],'distinct',m['distinct'],'repeats',m['repeat'],'nonminimal',m['nonminimal'])
    print('Pairs',m['pairs'])
    print(m['boundary'])

if __name__=='__main__':main()
