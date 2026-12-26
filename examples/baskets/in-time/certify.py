"""Check a removal order, an ending and its reasons. A valid objection is a report, too."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from check import code,deck,literal,number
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


def request(raw,cap,order,tickets):
    t,*words=grid(raw).split()
    require(order and cap and tickets and not re.search(r'\s',order+cap+tickets),
            'One cap, comma-separated order and ticket vector')
    issue=tickets=='issue'
    proposal=code(['*']*len(words)) if issue else tickets
    action=' '.join(['audit',t,cap,order,proposal]+words)
    width,k,words,seq,_=parse(action)
    if issue:
        answers=literal(width,k,words,seq)[-1]
        return ' '.join(['audit',t,cap,order,code(answers)]+words)
    return action

def ids(a):return [i+1 for i in sorted(a)]

def annotations(t,k,words,order,offered,actual):
    tests,final,before,marked,_=literal(t,k,words,order)
    cards=deck(t,k)
    def minimum(i,live):
        return ids(min((a for a,h in tests.items() if h&live=={i}),key=lambda v:(len(v),number(v))))
    out=[]
    for i,b in enumerate(actual):
        if not b:continue
        ok={j for j in range(t) if words[i][j]=='0'}
        entry={'quote':i+1,'turn':order.index(i)+1,'verified_card':b,
            'verified_items':ids(cards[b-1]&ok),
            'computed_shortest_at_turn':minimum(i,before[i]),
            'computed_shortest_at_end':minimum(i,final)}
        x=offered[i]
        if x and x!='*':
            entry['offered_items']=ids(cards[x-1]&ok)
            entry['also_matching_at_turn']=ids((marked[i][x-1]&before[i])-{i})
        out.append(entry)
    return out

def generate(line,raw,exes):
    line=' '.join(line.split())
    t,k,words,order,offered=parse(line)
    rows=trials(exes,[line])
    _,answer,actual=rows[0]
    kind,*detail=answer.split()
    files=sources(rows)
    base=['verify.py','check.py','certify.py','crosscheck.py']
    for folder in ('common','lean','rocq','rust','proof'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/folder).rglob('*') if p.is_file())
    messages={'ok':'The order produces this list. Every selected reason works at its turn.',
              'late':'The ending is right. The named test works at the end and fails at the turn.',
              'shared':'The ending is right. Another survivor matches the named test.',
              'lost':'The proposed list misses a previously supported test and cannot be the result.',
              'extra':'The proposed list has an unnecessary row and cannot be the result.',
              'early':'This ending is possible in a different order. The requested order gives a different list.'}
    meta={'format':'decision-time/1','request':line,'response':answer,'status':kind,
          'visible_source_sha256':None if raw is None else sha256(raw).hexdigest(),
          'cap':k,'order':[x+1 for x in order],'proposal':offered,'checked_cards':actual,
          'survivors':annotations(t,k,words,order,offered,actual),
          'interpretation':messages[kind],
          'proved':'The order is valid, would produce this checked list and has one timely test per survivor.'+
          ('' if kind=='ok' else ' '+{'late':'The flagged test works at the end but fails at its decision.',
           'shared':'The flagged test is shared even at the end.'}.get(kind,'The order cannot produce the proposed list.')),
          'boundary':'The reason code, shortest tests, price conversion and input selection are computed separately. Nothing attests that a person followed this schedule.',
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    if kind in ('shared','late'):meta['objection']={'quote':int(detail[0]),'rival':int(detail[1])}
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
    src.add_argument('--case',help='Direct flags, e.g. "audit 3 2 1,2,3 1,1,0 100 010 101"')
    parser.add_argument('--cap',help='With TSV, the largest number of items in a review')
    parser.add_argument('--order',help='With TSV, all quote positions in the order of attempted removal')
    parser.add_argument('--tickets',help='With TSV, use issue or one code per quote (0 omitted, * find a reason, positive integer for a chosen card)')
    parser.add_argument('--require-valid',action='store_true',help='Exit 2 for an objection even when its proof checked')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save sources and receipt in a new folder')
    dest.add_argument('--compare',type=Path,help='Compare against a saved review using your independently selected input')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory.')
    raw=None
    if args.tsv is not None:
        with args.tsv.open('rb') as f:raw=f.read(262145)
        line=request(raw,args.cap,args.order,args.tickets)
    else:
        require(args.cap is None and args.order is None and args.tickets is None,'Supply the cap and schedule in the direct request.')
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
    print('VERDICT',receipt['status'].upper(),receipt['interpretation'])
    print('Checked vector',code(receipt['checked_cards']))
    for p in receipt['survivors']:print('Survivor',p)
    print(receipt['boundary'])
    if args.require_valid and receipt['status']!='ok':raise SystemExit(2)

if __name__=='__main__':main()
