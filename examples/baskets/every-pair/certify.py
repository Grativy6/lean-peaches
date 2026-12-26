"""Test whether compulsory pairwise precedences are enough for a proposed ending."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from check import call,query,names,assess,active,greedy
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
    q=' '.join(['pairs',t,cap,kept]+words)
    parse(q)
    return q

def proposal_text(lean,t,k,m,seq,sufficient,pairs,final):
    ending='lean' if lean else 'v'
    content=(ROOT/'proof'/('Proposal.'+ending)).read_text().strip()
    values=('['+(', ' if lean else ';').join(str(seq.index(i)) for i in range(m))+']')
    text=['',content,'']
    bools=' '.join([str(pairs).lower(),str(final).lower()])
    base=f'{t} {k} {m} raw0 keep0'
    claim=f'Proposal {base} supplied {bools}'
    if lean:
        text.extend([f'def supplied (i : Nat) : Nat := {values}[i]?.getD 0',
                     f'theorem verdict : {claim} := by',
                     f'  exact proposal report_0 supplied {bools} rfl rfl rfl'])
    else:
        text.extend([f'Definition supplied (i : nat) : nat := nth i {values} 0.',
                     f'Theorem verdict : {claim}.',
                     f'Proof. exact (proposal {base} matrix0 {str(sufficient).lower()} report_0 supplied {bools} eq_refl eq_refl eq_refl). Qed.'])
    return ('\n'.join(text)+'\n').encode()

def ids(bits,width):return [j+1 for j in range(width) if bits>>j&1]

def sequence(order,m):
    if order is None:return None
    seq=[] if order=='-' else order.split(',')
    require(len(seq)==m and set(seq)=={str(i+1) for i in range(m)},'Supply each quote ID once.')
    return tuple(int(i)-1 for i in seq)

def generate(line,raw,exes,order=None):
    line=' '.join(line.split())
    t,k,words,kept=parse(line)
    seq=sequence(order,len(words))
    rows=trials(exes,[line])
    _,answer,need,choices,true_count,pair_count=rows[0]
    kind=answer.split()[0]
    files=sources(rows)
    offered=None
    if seq is not None and true_count:
        result=assess(set(kept),need,choices,seq)
        query0=query(t,k,words,kept,'order',names(seq))
        for tool in exes:require(call(tool,[query0])==[result],'proposal')
        passed=not result.startswith('pair ')
        accepted=result=='works'
        require(accepted==(greedy(active(t,k,words),seq)==set(kept)),'outcome')
        offered={'pairs_pass':passed,'ending_reached':accepted,'code':result}
        for name in files:
            files[name]+=proposal_text(name.endswith('lean'),t,k,len(words),seq,kind=='exact',passed,accepted)
    base=['verify.py','check.py','crosscheck.py','certify.py']
    for name in ('proof','common','lean','rocq','rust'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    meta={'format':'all-pairs/1','request':line,'flags_reply':answer,
          'visible_source_sha256':None if raw is None else sha256(raw).hexdigest(),
          'survivors':[i+1 for i in sorted(kept)],'status':kind,'cap':k,
          'pairs_sufficient':(kind=='exact') if true_count else None,
          'supplied_order':[i+1 for i in seq] if seq is not None else None,
          'order_check':offered,
          'computed_counts':{'legal':true_count,'pair_compatible':pair_count if true_count else None},
          'proved':('The pair graph, per-quote alternatives and sufficiency verdict apply to this attainable ending.' if true_count else
                    'This ending cannot occur. There is no usable precedence graph to inspect.'),
          'boundary':'All claims depend on this procedure and the supplied item comparisons. Counts use literal finite replay. The historical order and source authenticity stay open.',
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    if true_count:
        meta['required_before']={str(i+1):[j+1 for j in sorted(before)] for i,before in need.items()}
        meta['alternatives']={str(i+1):[{'prior':ids(u,len(words)),'items':ids(v,t)}
                                      for u,v in sets.items()] for i,sets in choices.items()}
    if kind=='gap':meta['counterexample']=[int(x) for x in answer.split()[2].split(',')]
    files['review.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
    return files,rows

def replay_checked(d,files,rows):
    p=json.loads(files['review.json'])
    replay(d,files,rows,['proposal','verdict'] if p['order_check'] is not None else [])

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
    src.add_argument('--case',help='Direct flags, e.g. "pairs 4 1 3,4 0111 1011 1100 0011 0110"')
    parser.add_argument('--cap',help='With TSV, the largest number of items in a review')
    parser.add_argument('--keep',help='With TSV, a comma-separated list of retained IDs, or - for none')
    parser.add_argument('--order',help='Optional attempt order of all IDs. Try 1,3,4,2,5.')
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
        files,rows=generate(line,raw,programs(d),args.order)
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay_checked(d,files,rows)
        if args.tsv:require(digest(args.tsv)==sha256(raw).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    receipt=json.loads(files['review.json'])
    print('STATUS',receipt['status'],receipt['proved'])
    print('Enumerated',receipt['computed_counts'])
    if receipt['order_check'] is not None:print('SUPPLIED',receipt['order_check'])
    if 'alternatives' in receipt:print('Complete alternatives',receipt['alternatives'])
    print(receipt['boundary'])

if __name__=='__main__':main()
