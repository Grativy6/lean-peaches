"""A local interval certificate. Read one ledger or one receipt at a time. No writes."""
import argparse,json,sys
from pathlib import Path
def require(ok,why):
    if not ok:raise ValueError(why)
def num(x,n):return type(x)is int and 0<=x<=n
def label(x):return type(x)is str and x and x==x.strip() and x.isprintable()
def distinct(pairs):
    d={}
    for k,v in pairs:
        require(k not in d,'Duplicate JSON key')
        d[k]=v
    return d
def read(p):
    require(p.stat().st_size<=2**20,'File limit for this demonstration is one MiB')
    return json.loads(p.read_text(encoding='utf8'),object_pairs_hook=distinct)
def check_header(x,kind,extra):
    require(type(x)is dict and set(x)=={'format','scope','labels','view',*extra} and x['format']==kind,'Unexpected fields or format')
    require(label(x['scope']),'Missing scope')
    names=x['labels']
    require(type(names)is list and len(names)<=17 and all(map(label,names)) and len(names)==len(set(names)),'Use up to 17 distinct receipt labels in bit order')
    limit=(1<<len(names))-1
    require(num(x['view'],limit),'Invalid query view')
    return limit

def gap(x,y):return (x&~y).bit_count()
def verify_rows(rows,limit):
    require(type(rows)is list and len(rows)<=256,'Use at most 256 supplied rows')
    for row in rows:
        require(type(row)is list and len(row)==2 and num(row[0],limit)and num(row[1],row[0].bit_count()),'Invalid mask or grant')
    for i,(x,u)in enumerate(rows):
        for j,(y,v)in enumerate(rows):
            require(u<=v+gap(x,y),f'Rows {i+1} and {j+1} conflict at view {x&y}')
    return sorted({(0,0)}|set(map(tuple,rows)))

def full(d):
    limit=check_header(d,'PEACHES-rows-v1',['rows'])
    return verify_rows(d['rows'],limit)

def make(d):
    rows=full(d);s=d['view']
    low=max(u-gap(x,s) for x,u in rows)
    high=min(v+gap(s,y) for y,v in rows)
    a=[i for i in rows if i[1]-gap(i[0],s)==low]
    b=[i for i in rows if i[1]+gap(s,i[0])==high]
    # Prefer a repeated or implicit source when several optimal certificates tie.
    _,(x,u),(y,v)=min((len({i[0],j[0]}-{0}),i,j) for i in a for j in b)
    return {'format':'PEACHES-interval-v1','scope':d['scope'],'labels':list(d['labels']),'view':s,
        'anchors':[[x,u],[y,v]],'range':[low,high],
        'slack':v+gap(x,y)-u,'outside':gap(x&y,s)+gap(s,x|y)}

def verify(ticket,table=None):
    limit=check_header(ticket,'PEACHES-interval-v1',['anchors','range','slack','outside'])
    stored=ticket['anchors']
    verify_rows(stored,limit)
    require(len(stored)==2,'Supply two ordered sources, possibly repeated or the implicit empty row')
    s=ticket['view'];(x,u),(y,v)=stored
    low=u-gap(x,s);high=v+gap(s,y)
    require(type(ticket['range'])is list and len(ticket['range'])==2 and
        all(num(a,s.bit_count())for a in ticket['range']) and ticket['range']==[low,high],'Range mismatch')
    require(0<=low<=high<=s.bit_count(),'Out-of-range interval')
    require(num(ticket['slack'],17) and ticket['slack']==v+gap(x,y)-u,'Wrong slack')
    require(num(ticket['outside'],17) and ticket['outside']==gap(x&y,s)+gap(s,x|y),'Wrong distance')
    require(high-low==ticket['slack']+ticket['outside'],'Width mismatch')
    # A pair may be consistent yet point the wrong way. Both endpoints must be attained.
    mini={**{k:ticket[k]for k in ['scope','labels','view']},'format':'PEACHES-rows-v1','rows':stored}
    require(make(mini)['range']==ticket['range'],'The two rows tighten this claimed range further')
    result=dict(status='pair-only',interval=[low,high],width=high-low,explicitRows=len({x,y}-{0}))
    if table is not None:
        allrows=full(table)
        require(all(ticket[k]==table[k]for k in ('scope','labels','view')),'Scope, bit order or query differs')
        require(all(tuple(row)in allrows for row in stored),'Named source absent from supplied ledger')
        here=make(table)['range']
        require(low<=here[0]<=here[1]<=high,'Containment error')
        result.update(status='same-interval'if here==[low,high] else 'narrower',ledgerInterval=here)
    return result

def main():
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='action',required=True)
    sub.add_parser('make',help='Print a certificate for the supplied rows').add_argument('ledger',type=Path)
    v=sub.add_parser('verify',help='Test the pair, optionally comparing with a reference')
    v.add_argument('ticket',type=Path);v.add_argument('--against',type=Path)
    args=p.parse_args()
    try:
        if args.action=='make':
            d=read(args.ledger)
            obj=make(d);verify(obj,d)
        else:obj=verify(read(args.ticket),read(args.against)if args.against else None)
    except (ValueError,OSError,RecursionError)as exc:
        print(str(exc),file=sys.stderr);return 2
    print(json.dumps(obj,ensure_ascii=True,indent=2))
    return int(obj.get('status')=='narrower')
if __name__=='__main__':sys.exit(main())
