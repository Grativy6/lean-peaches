"""Does replacing Blue with Gold preserve every favorable order? Check the reverse too."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from crosscheck import trial,number,sources,prepare,replay,parse,programs
from check import names,bits,call,active,greedy,reason,headings,bitword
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

def request(pair,caps):
    require(pair is not None and len(pair)==2 and caps and len(caps)==2,'Provide both sheets and two item caps')
    t,x,old=grid(pair[0]);h,y,new=grid(pair[1])
    require(old==new,'Compare the same broad quote and rival labels in the same column order')
    k,l=map(number,caps)
    q=' '.join(['compare',str(t),str(k),str(h),str(l),str(len(x)),*x,*y])
    parse(q)
    return q

def chosen(req,order,tools):
    if order is None:return None
    sides=parse(req);m=len(sides[0][2])
    require(type(order) is str and len(order)<=32,'Short order required')
    w=[number(q)-1 for q in order.split(',')]
    require(sorted(w)==list(range(m+1)),'Test every position from 1 exactly once')
    mask=bits(i-1 for i in w[:w.index(0)])
    answers=[]
    for t,k,x in sides:
        why=reason(headings(t,k,x),mask)
        ok=greedy(active(t,k,[bitword(t,0),*x]),w)=={0}
        require(ok==bool(why),'Literal schedule')
        answers.append(why)
    command='order '+req.split(' ',1)[1]+' '+order
    expected=f'set {mask} blue {answers[0]} gold {answers[1]}'
    for exe in tools:require(call(exe,[command])==[expected],'Supplied order disagreement')
    return dict(order=[i+1 for i in w],blue=bool(answers[0]),gold=bool(answers[1]),response=expected)

def attach(line,pick,files):
    if pick is None:return
    (t,k,x),(h,l,y)=parse(line)
    w=[i-1 for i in pick['order']];clock=[w.index(j) for j in range(len(w))]
    m=len(x);u=str(pick['blue']).lower();v=str(pick['gold']).lower()
    body=f'{m} {t} {k} blue0 {h} {l} gold0 selected clock {u} {v}'
    for file,ext in [('Invoice.lean','lean'),('Invoice.v','v')]:
        data=(ROOT/'proof'/('Turn.'+ext)).read_text().rstrip()+'\n'
        for name,values in [('selected',w),('clock',clock)]:
            if ext=='lean':
                data+=f'def {name} (i : Nat) : Nat := {values}[i]?.getD 0\n'
            else:
                vs=';'.join(map(str,values))
                data+=f'Definition {name} (i : nat) : nat := nth i [{vs}] 0.\n'
        if ext=='lean':
            data+=f'theorem selected_order : PerOrder {body} := by\n  exact chosen {body} rfl rfl rfl rfl\n'
        else:
            data+=f'Theorem selected_order : PerOrder {body}.\nProof. exact (chosen {body} eq_refl eq_refl eq_refl eq_refl). Qed.\n'
        files[file]+=b'\n'+data.encode()

def generate(line,raw,exes,order=None):
    (t,k,x),(h,l,y)=parse(line)
    line=' '.join(line.split())
    if raw is not None:require(request(raw,(str(k),str(l)))==line,'Changed sheets')
    result=trial(exes,line);rows=[result]
    pick=chosen(line,order,exes[0])
    files=sources(rows);attach(line,pick,files)
    base=['verify.py','check.py','crosscheck.py','certify.py']
    for name in ('proof','common','lean','rocq','rust'):
        base.extend(p.relative_to(ROOT).as_posix() for p in (ROOT/name).rglob('*') if p.is_file())
    neither,old,new,both=result['totals']
    meta={'format':'same-score/1',**result,'supplied_order':pick,
          'visible_source_sha256':None if raw is None else [sha256(s).hexdigest() for s in raw],
          'counts_in_order':['neither','blue_only','gold_only','both'],
          'position_rows':'The first row places the broad quote first. Each row uses counts_in_order.',
          'indexing':'Quote positions and selection IDs start at 1. Position 1 matches all items. Rival masks put the first rival at bit zero. Selection IDs follow increasing item masks, with the first item at bit zero.',
          'blue_passes':old+both,'gold_passes':new+both,'changes':old+new,
          'decision':'same favorable orders' if not old+new else 'different favorable orders',
          'proved':'All four cross-counts, both directions of preservation or a concrete switch per failed direction, and the minimal groups. A supplied order also receives a verdict in each language.',
          'boundary':'Comparison flags, order, alignment and identity are inputs. Position subtotals here are a finite replay. No conclusion about actual review history, legal clearance or who deserves an award.',
          'proof_sha256':{name:sha256(b).hexdigest() for name,b in files.items()},
          'kit_sha256':{name:digest(ROOT/name) for name in sorted(base)}}
    files['review.json']=(json.dumps(meta,indent=2,sort_keys=True)+'\n').encode()
    return files,rows

def replay_pair(d,b,rows):
    more=('chosen','selected_order') if json.loads(b['review.json'])['supplied_order'] is not None else ()
    replay(d,b,rows,more)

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
    src.add_argument('--sheets',type=Path,nargs=2,help='Blue and Gold tab-separated price files, broad quote first')
    src.add_argument('--case',help='Direct comparison words, including both item caps')
    parser.add_argument('--caps',nargs=2,help='One cap per sheet, Blue then Gold')
    parser.add_argument('--order',help='Optional full order, e.g. 4,5,1,2,3,6')
    dest=parser.add_mutually_exclusive_group()
    dest.add_argument('--save',type=Path,help='Save handoff to a new directory')
    dest.add_argument('--compare',type=Path,help='Compare regenerated files with a previously saved review')
    args=parser.parse_args()
    if args.save:require(not args.save.exists(),'Choose a new output directory')
    raw=None
    if args.sheets is not None:
        raw=[]
        for path in args.sheets:
            with path.open('rb') as f:raw.append(f.read(262145))
        line=request(raw,args.caps)
    else:
        require(args.caps is None,'Supply both caps in the direct request.')
        line=args.case
        parse(line)
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        files,rows=generate(line,raw,programs(d),args.order)
        if args.compare:compare(args.compare,files)
        prepare(d)
        replay_pair(d,files,rows)
        if raw is not None:
            for path,source in zip(args.sheets,raw,strict=True):
                require(digest(path)==sha256(source).hexdigest(),'Source changed during review')
        if args.save:export(args.save,files)
        if args.compare:print('PASS manifest and both proof sources match the separate input.')
    m=json.loads(files['review.json'])
    print('STATUS',m['decision'],m['totals'])
    print('Blue to Gold',m['blue_to_gold'])
    print('Gold to Blue',m['gold_to_blue'])
    if m['supplied_order']:print('Requested order',m['supplied_order'])
    print(m['boundary'])

if __name__=='__main__':main()
