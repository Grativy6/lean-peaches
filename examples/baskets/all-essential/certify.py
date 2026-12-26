"""Certify a capped working list and an alternative found by exact enumeration."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from math import factorial
from check import build,call,encode,active
from crosscheck import trials,sources,prepare,replay,parse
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
    require(3<=len(headers)<=12 and headers[:2]==['Line','Invoice'],
            'Expected Line, Invoice and 1 to 10 named quote columns separated by tabs')
    require(all(len(row)==len(headers) for row in rows),'Missing or extra cell')
    for labels in [headers,[r[0] for r in rows[1:]]]:
        require(all(x==x.strip() and 0<len(x)<=80 and not re.search(r'[\x00-\x1f\x7f]',x)
                    for x in labels) and len(labels)==len(set(labels)),
                'Labels must be distinct and nonempty, without edge whitespace or controls')
    values=[[cents(x) for x in r[1:]] for r in rows[1:]]
    masks=[''.join('0' if row[0]==row[j] else '1' for row in values) or '-'
           for j in range(1,len(headers)-1)]
    return ' '.join([str(len(values))]+masks)


def request(raw,cap,order):
    t,*words=grid(raw).split()
    require(order and cap and not re.search(r'\s',order+cap),'One cap and one comma-separated order')
    line=' '.join(['run',t,cap,order]+words)
    parse(line)
    return line

def distribution(exes,t,k,words):
    query=encode(t,k,words)
    left,right=(call(x,[query])[0] for x in exes)
    require(left==right and left.startswith('orders '),'order readers')
    dist=dict(tuple(map(int,p.split(':'))) for p in left.split()[1:])
    require(sum(dist.values())==factorial(len(words)) and min(dist.values())>=1,'order counts')
    # Check the set of possible endpoints without using orders.
    tests=list(active(t,k,words).values())
    viable=set()
    for s in range(1<<len(words)):
        ids={j for j in range(len(words)) if s>>j&1}
        matched=[a&ids for a in tests]
        if all(matched) and all({j} in matched for j in ids):viable.add(s)
    require(viable==set(dist),'endpoints versus subsets')
    return dist

def ids(mask):
    return [i+1 for i in range(mask.bit_length()) if mask>>i&1]

def detail(reply):
    out=[]
    for row in reply.split()[1:]:
        i,w=map(int,row.split(':'))
        out.append({'quote':i,'sole_match_for':ids(w)})
    return out

def generate(line,raw,exes):
    line=' '.join(line.split())
    t,k,words,order=parse(line)
    dist=distribution(exes,t,k,words)
    best=min(dist,key=lambda v:(v.bit_count(),v))
    route=sorted(range(len(words)),key=lambda i:(best>>i)&1)
    other=encode(t,k,words,route)
    rows=trials(exes,[line,other])
    saved=[detail(v) for q,v in rows]
    masks=[sum(1<<(p['quote']-1) for p in case) for case in saved]
    require(masks[0] in dist and masks[1]==best,'requested and comparison list')
    files=sources(rows)
    base=['verify.py','check.py','certify.py','crosscheck.py']
    for folder in ('common','lean','rocq','rust','proof'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/folder).rglob('*') if p.is_file())
    meta={'format':'essential/1','request':line,'comparison':other,
          'visible_source_sha256':None if raw is None else sha256(raw).hexdigest(),
          'cap':k,'order':[x+1 for x in order],
          'report_0':saved[0],'report_1':saved[1],
          'proved':'Both listed subsets preserve all allowed match answers. Every retained quote has a listed sole-match test within that cap.',
          'computed':{'minimum_size':len(saved[1]),'excess':len(saved[0])-len(saved[1]),
                      'orders':[{'keep':ids(s),'count':dist[s]} for s in sorted(dist)]},
          'boundary':'The order replay, diagram, enumeration and input conversion use ordinary code. The formal conclusions concern only the lists, binary comparisons, tests and cap. Keep the source records.',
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
    src.add_argument('--tsv',type=Path,help='Aligned items for review. Use only approved values.')
    src.add_argument('--case',help='Direct flags, e.g. "run 2 1 3,1,2 01 10 00"')
    parser.add_argument('--cap',help='With TSV, the largest number of items in a review')
    parser.add_argument('--order',help='With TSV, all quote positions in the order of attempted removal')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save sources and receipt in a new folder')
    dest.add_argument('--compare',type=Path,help='Compare against a saved review using your independently selected input')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory.')
    raw=None
    if args.tsv is not None:
        with args.tsv.open('rb') as f:raw=f.read(262145)
        line=request(raw,args.cap,args.order)
    else:
        require(args.cap is None and args.order is None,'Supply the cap and schedule in the direct request.')
        line=args.case
        parse(line)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(line,raw,[build(d,o) for o in (0,3)])
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if args.tsv:require(digest(args.tsv)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    receipt=json.loads(files['review.json'])
    print(receipt['proved'])
    print('Requested schedule',receipt['report_0'])
    print('Comparison list',receipt['report_1'])
    print('Extra quotes in this result',receipt['computed']['excess'])
    print(receipt['boundary'])

if __name__=='__main__':main()
