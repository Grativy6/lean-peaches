"""Check the indispensable prior groups for every surviving quote."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from crosscheck import trials,sources,prepare,replay,parse,programs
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
    require(3<=len(headers)<=7 and headers[:2]==['Line','Invoice'],
            'Expected Line, Invoice and 1 to 5 named quote columns separated by tabs')
    require(all(len(row)==len(headers) for row in rows),'Missing or extra cell')
    for labels in [headers,[r[0] for r in rows[1:]]]:
        require(all(x==x.strip() and 0<len(x)<=80 and not re.search(r'[\x00-\x1f\x7f]',x)
                    for x in labels) and len(labels)==len(set(labels)),
                'Labels must be distinct and nonempty, without edge whitespace or controls')
    values=[[cents(x) for x in r[1:]] for r in rows[1:]]
    masks=[''.join('0' if row[0]==row[j] else '1' for row in values) or '-'
           for j in range(1,len(headers)-1)]
    return ' '.join([str(len(values))]+masks)


def request(raw,cap,kept):
    t,*words=grid(raw).split()
    require(kept and cap and not re.search(r'\s',kept+cap),'Provide a cap and a comma-separated sequence or dash')
    q=' '.join(['groups',t,cap,kept]+words)
    parse(q)
    return q

def generate(line,raw,exes):
    line=' '.join(line.split())
    t,k,words,kept=parse(line)
    rows=trials(exes,[line])
    _,answer,bundles,legal=rows[0]
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py']
    for name in ('proof','common','lean','rocq','rust'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    status,num,*_=answer.split()
    rules=[]
    for i,groups in bundles.items():
        for group,route,tests in groups:
            rules.append({'survivor':i+1,'at_least_one_earlier':[x+1 for x in group],
              'order_missing_only_this_rule':[x+1 for x in route],
              'private_items_by_member':{str(x+1):[y+1 for y in range(t) if mask>>y&1]
                                     for x,mask in tests.items()}})
    meta={'format':'before-groups/1','request':line,'response':answer,'status':status,
          'visible_source_sha256':None if raw is None else sha256(raw).hexdigest(),
          'cap':k,'survivors':[i+1 for i in sorted(kept)],'computed_schedule_count':legal,
          'minimum_width':int(num) if status=='ok' else None,
          'requirements':rules if status=='ok' else None,
          'proved':('The listed groups give all indispensable rules. Each supplied challenge violates only that rule. Each private test justifies its named member. The maximum group size is necessary and sufficient.'
                    if status=='ok' else 'The proposed list cannot result from the stated review.'),
          'boundary':'The calculation uses supplied comparison flags. Invoice authority requires separate evidence. The order count is finite replay. Neither examples nor proposed orders establish historical events.',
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
    src.add_argument('--case',help='Direct flags, e.g. "groups 4 1 3,4 0111 1011 1100 0011 0110"')
    parser.add_argument('--cap',help='With TSV, the largest number of items in a review')
    parser.add_argument('--keep',help='With TSV, a comma-separated list of retained IDs, or - for none')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save sources and receipt in a new folder')
    dest.add_argument('--compare',type=Path,help='Compare against a saved review using your independently selected input')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory.')
    raw=None
    if args.tsv is not None:
        with args.tsv.open('rb') as f:raw=f.read(262145)
        line=request(raw,args.cap,args.keep)
    else:
        require(args.cap is None and args.keep is None,'Supply the cap and selection in the direct request.')
        line=args.case
        parse(line)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(line,raw,programs(d))
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if args.tsv:require(digest(args.tsv)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    receipt=json.loads(files['review.json'])
    print('STATUS',receipt['status'],receipt['proved'])
    print('Verified width',receipt['minimum_width'])
    for rule in receipt['requirements'] or []:print('RULE',rule)
    print(receipt['boundary'])

if __name__=='__main__':main()
