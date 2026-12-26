"""Audit a stale card, a different order and altered evidence."""
from tempfile import TemporaryDirectory
from pathlib import Path
import json
from certify import ROOT,common,request,generate,compare,export,prepare,replay,programs,require

def reject(f,title):
    try:f()
    except (ValueError,FileExistsError):
        print('REJECT',title)
        return
    raise ValueError('unexpected success '+title)

if __name__=='__main__':
    common()
    raw=(ROOT/'visible.tsv').read_bytes()
    line=request(raw,'2','1,2,3','1,1,0')
    require(line=='audit 3 2 1,2,3 1,1,0 100 010 101','flags')
    with TemporaryDirectory() as temp:
        d=Path(temp)
        exes=programs(d)
        prepare(d)
        b,rows=generate(line,raw,exes)
        meta=json.loads(b['review.json'])
        a=meta['survivors'][0]
        require(meta['status']=='late' and meta['objection']=={'quote':1,'rival':3} and
                a['offered_items']==[2] and a['computed_shortest_at_turn']==[2,3] and
                a['computed_shortest_at_end']==[2] and a['verified_items']==[2,3],'decision timing')
        replay(d,b,rows)
        saved=d/'saved'
        export(saved,b)
        compare(saved,generate(line,raw,exes)[0])
        reject(lambda:export(saved,b),'existing directory')
        alt,_=generate(request(raw,'2','1,2,3','issue'),raw,exes)
        require(json.loads(alt['review.json'])['status']=='ok','fresh selection')
        reject(lambda:compare(saved,alt),'substituted repair')
        other,ys=generate(request(raw,'2','3,1,2','1,1,0'),raw,exes)
        require(json.loads(other['review.json'])['status']=='ok','later decision')
        replay(d,other,ys)
        reject(lambda:compare(saved,other),'order only')
        reject(lambda:compare(saved,generate(request(raw,'1','1,2,3','1,1,0'),raw,exes)[0]),'changed cap')
        reject(lambda:compare(saved,generate(line,None,exes)[0]),'flags instead of sheet')
        for note,edited in [('price with same flag',raw.replace(b'460',b'490')),
                            ('changed match',raw.replace(b'460',b'450')),
                            ('column identity',raw.replace(b'Quote A',b'Quote AA'))]:
            fresh,_=generate(request(edited,'2','1,2,3','1,1,0'),edited,exes)
            reject(lambda:compare(saved,fresh),note)
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for cap,order,ticket in [('2','1,2','1,1,0'),('1','1,2,2','0,0,1'),('1','1,2,5','issue'),
                             ('02','1,2,3','issue'),('18','1,2,3','issue'),('1','1,2,3','4,0,1'),
                             ('2','1,2,3','*,0'),('1','1,2,3',' 1,1,1')]:
            reject(lambda:request(raw,cap,order,ticket),'invalid cap, order or card')
        for invalid in (raw.replace(b'460',b''),raw.replace(b'120',b'?'),raw.replace(b'Quote A',b'Quote B')):
            reject(lambda:request(invalid,'1','1,2,3','issue'),'bad input')
        compare(saved,b)
        print('PASS a late witness, an amended witness, an amended order and handoff controls.')
