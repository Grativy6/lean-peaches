"""Inspect a review and certify a disputed rule under both numbering schemes."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from crosscheck import trial,number,sources,prepare,replay,parse,programs
from check import cards,names,sheet,literal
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
    require(3<=len(headers)<=9 and headers[:2]==['Line','Invoice'],
            'Expected Line, Invoice and 1 to 7 named quote columns separated by tabs')
    require(all(len(row)==len(headers) for row in rows),'Missing or extra cell')
    for labels in [headers,[r[0] for r in rows[1:]]]:
        require(all(x==x.strip() and 0<len(x)<=80 and not re.search(r'[\x00-\x1f\x7f]',x)
                    for x in labels) and len(labels)==len(set(labels)),
                'Labels must be distinct and nonempty, without edge whitespace or controls')
    values=[[cents(x) for x in r[1:]] for r in rows[1:]]
    masks=[''.join('0' if row[0]==row[j] else '1' for row in values) or '-'
           for j in range(1,len(headers)-1)]
    return len(values),masks

def request(raw,cap,order):
    t,words=grid(raw)
    k=number(cap)
    require(k<=17 and order and not re.search(r'\s',order),'Provide an item cap and a complete comma-separated permutation')
    require('1' not in words[0],'The first quote must match every item')
    keys=cards(t,k)
    p=[]
    for j,w in enumerate(words[1:],2):
        mask=sum(1<<i for i,c in enumerate(w) if c=='0')
        require(mask in keys,f'Quote {j} must match exactly {min(t,k)} items')
        p.append(keys.index(mask))
    require(literal(t,k,p)==words,'Lost an item position')
    q='review '+sheet(t,k,p)+' '+order
    parse(q)
    return q

def generate(line,raw,exes,pick=None):
    t,k,p,w=parse(line)
    line=' '.join(line.split())
    if raw is not None:
        require(request(raw,str(k),names(w))==line,'Different input sheet or order')
    row=trial(exes,line,pick)
    rows=[row];files=sources(rows)
    keys=cards(t,k)
    def items(b):return [j+1 for j in range(t) if keys[b]>>j&1]
    base=['verify.py','check.py','crosscheck.py','certify.py']
    for name in ('proof','common','lean','rocq','rust'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    brief=[{'global_id':r['global_id'],'missed_id':r['local'],
            'members_in_block_order':[x+1 for x in r['members']],
            'order_missing_only_this_rule':[x+1 for x in r['probe']]} for r in row['examples']]
    b=row['cleared']
    meta={'format':'rule-book/1','request':line,'response':row['reply'],
          'visible_source_sha256':None if raw is None else sha256(raw).hexdigest(),
          'cap':k,'rows':len(p)+1,'test_order':[i+1 for i in w],'target':[1],
          'indexing':'Quote positions, block numbers and item positions start at one. Rule IDs in either list start at zero. Groups follow ascending numeric masks with the first item at bit zero.',
          'comparison_words':row['words'],'block_of_specialist':[x+1 for x in p],
          'items_per_block':[items(i) for i in range(len(keys))],
          'status':'compatible' if row['ending'] else 'different ending',
          'required_lines':row['total'],'missed_lines':row['missed'],
          'cleared_block':None if b is None else b+1,'challenges':brief,
          'proved':'Minimum sizes of the full and missed checklists, the final broad-only verdict on the supplied flags, and the displayed rule IDs with isolated challenge orders or a cleared block.',
          'boundary':'The comparison flags and order are inputs. Approval, price interpretation, the original source and what someone actually did need their own evidence.',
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
    src.add_argument('--case',help='Direct block map, e.g. "review 3 1 1,2,3,1,2,3 3,1,2,4,5,6,7"')
    parser.add_argument('--cap',help='With TSV, the largest number of items in a review')
    parser.add_argument('--order',help='With TSV, all one-based quote IDs in test order')
    parser.add_argument('--pick',help='Zero-based index in the missed list. The first is included automatically if available.')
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
        require(args.cap is None and args.order is None,'Supply the cap and order in the direct request.')
        line=args.case
        parse(line)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(line,raw,programs(d),args.pick)
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay(d,files,rows)
        if args.tsv:require(digest(args.tsv)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    receipt=json.loads(files['review.json'])
    print('STATUS',receipt['status'],receipt['proved'])
    print('Required',receipt['required_lines'],'missed',receipt['missed_lines'])
    if receipt['cleared_block']:print('BLOCK',receipt['cleared_block'])
    for rule in receipt['challenges']:print('RULE',rule)
    print(receipt['boundary'])

if __name__=='__main__':main()
