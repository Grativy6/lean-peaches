"""Compare schedule counts and verify the effect of interchanging two neighboring omissions."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from check import alternative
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
    return ' '.join([str(len(values))]+masks)


def request(raw,cap,drops,swap=None):
    t,*words=grid(raw).split()
    require(drops and cap and not re.search(r'\s',drops+cap),'Provide a cap and a comma-separated sequence or dash')
    if swap is not None:require(re.fullmatch('[1-9][0-9]?',swap),'One-based swap position')
    q=' '.join((['count',t,cap,drops] if swap is None else ['swap',t,cap,drops,swap])+words)
    parse(q)
    return q

def generate(line,raw,exes):
    line=' '.join(line.split())
    t,k,words,drops,p=parse(line)
    rows=trials(exes,[line])
    _,answer,plans=rows[0]
    logs=[drops] if p is None else [drops,alternative(drops,p)]
    outputs=[]
    for log,plan in zip(logs,plans,strict=True):
        msg,ref,waits,rates,masks=plan
        kind,num,*_=msg.split()
        item={'omission_order':[i+1 for i in log],'count':int(num) if kind=='ok' else 0,
              'status':kind,'removable_counts':rates,
              'slot_counts':[len(log)+1+j-h for j,(_,h,mask) in enumerate(waits)],
              'removable_quote_ids':[[i+1 for i in range(len(words)) if x>>i&1] for x in masks]}
        outputs.append(item)
    same=None
    if p is not None and outputs[0]['count']:
        same=outputs[0]['count']*outputs[0]['removable_counts'][p+1]
        require(same==outputs[1]['count']*outputs[1]['removable_counts'][p+1],'local comparison')
    files=sources(rows)
    base=['verify.py','check.py','crosscheck.py','certify.py']
    for name in ('proof','common','lean','rocq','rust'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    meta={'format':'missing-factors/1','request':line,'result':answer,
          'visible_source_sha256':None if raw is None else sha256(raw).hexdigest(),
          'survivors':[i+1 for i in range(len(words)) if i not in drops],
          'cap':k,'swap_position':None if p is None else p+1,
          'common_product_at_change':same,'logs':outputs,
          'proved':('No order produces the proposed ending with the listed omission sequence or sequences.'
              if not outputs[0]['count'] else
              'Each count and the removable quote positions are exact. The two factor lists multiply to the factorial of the number of quotes.'+
              ('' if p is None else ' The measured counts at the changed prefix give the same cross-product.')),
          'boundary':'The formal labels are column positions. Price conversion, supplier names and input selection require separate evidence. No historical order is asserted.',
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
    src.add_argument('--case',help='Direct flags, e.g. "swap 4 1 4,5 1 0111 1011 1100 0011 0110"')
    parser.add_argument('--cap',help='With TSV, the largest number of items in a review')
    parser.add_argument('--omit',help='With TSV, the complete ordered subsequence of omitted IDs, or - for none')
    parser.add_argument('--swap',help='With TSV, interchange the given omission position and its successor, starting at 1')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save sources and receipt in a new folder')
    dest.add_argument('--compare',type=Path,help='Compare against a saved review using your independently selected input')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory.')
    raw=None
    if args.tsv is not None:
        with args.tsv.open('rb') as f:raw=f.read(262145)
        line=request(raw,args.cap,args.omit,args.swap)
    else:
        require(args.cap is None and args.omit is None and args.swap is None,'Supply the cap and schedule in the direct request.')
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
    for log in receipt['logs']:
        print('Omissions',log['omission_order'],'schedules',log['count'],'removable',log['removable_counts'],'slots',log['slot_counts'])
    if receipt['common_product_at_change'] is not None:print('At the swap',receipt['common_product_at_change'])
    print(receipt['proved'])
    print(receipt['boundary'])

if __name__=='__main__':main()
