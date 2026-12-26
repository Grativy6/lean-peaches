"""Check the necessary pairs, missing choices, actual replay, and changes in scope."""
from tempfile import TemporaryDirectory
from pathlib import Path
import json
from certify import ROOT,common,request,generate,compare,export,prepare,replay_checked,programs,require

def reject(f,title):
    try:f()
    except (ValueError,FileExistsError):
        print('REJECT',title)
        return
    raise ValueError('unexpected success '+title)

if __name__=='__main__':
    common()
    raw=(ROOT/'visible.tsv').read_bytes()
    line=request(raw,'1','3,4')
    seq='1,3,4,2,5'
    require(line=='pairs 4 1 3,4 0111 1011 1100 0011 0110','flags')
    with TemporaryDirectory() as temp:
        d=Path(temp)
        exes=programs(d)
        prepare(d)
        b,rows=generate(line,raw,exes,seq)
        meta=json.loads(b['review.json'])
        require(meta['status']=='gap' and meta['computed_counts']=={'legal':70,'pair_compatible':120},'gap')
        require(meta['order_check']=={'pairs_pass':True,'ending_reached':False,'code':'choice 4'},'specific miss')
        require(meta['alternatives']['4']==[{'prior':[2],'items':[2]},{'prior':[1,5],'items':[1]}],'reasons')
        replay_checked(d,b,rows)
        saved=d/'saved'
        export(saved,b)
        compare(saved,generate(line,raw,exes,seq)[0])
        reject(lambda:export(saved,b),'existing directory')
        reject(lambda:compare(saved,generate(line,raw,exes)[0]),'removed order')
        for candidate in ['1,2,3','1,1,3,4,5','0,1,2,3,4','01,2,3,4,5','-']:
            reject(lambda:generate(line,raw,exes,candidate),'invalid order')
        alt,y=generate(line,raw,exes,'1,5,4,2,3')
        require(json.loads(alt['review.json'])['order_check']['code']=='works','allowed order')
        replay_checked(d,alt,y)
        reject(lambda:compare(saved,alt),'exchanged for an accepted schedule')
        other,z=generate(request(raw,'1','1,2,3'),raw,exes,'1,2,3,4,5')
        m=json.loads(other['review.json'])
        require(m['pairs_sufficient'] and m['order_check']['code']=='pair 4 1','required predecessor')
        replay_checked(d,other,z)
        reject(lambda:compare(saved,other),'different list')
        nobody,ys=generate(request(raw,'2','3,4'),raw,exes,seq)
        m=json.loads(nobody['review.json'])
        require(m['status']=='lost' and m['pairs_sufficient'] is None and m['order_check'] is None,'infeasible')
        replay_checked(d,nobody,ys)
        reject(lambda:compare(saved,nobody),'changed cap')
        reject(lambda:compare(saved,generate(line,None,exes,seq)[0]),'without sheet')
        for note,edited in [('amount same flag',raw.replace(b'460',b'490')),
                            ('changed flag',raw.replace(b'460',b'450')),
                            ('column identity',raw.replace(b'Quote A',b'Quote AA'))]:
            fresh,_=generate(request(edited,'1','3,4'),edited,exes,seq)
            reject(lambda:compare(saved,fresh),note)
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for cap,order in [('1','5,5'),('1','0'),('1','6'),('00','1'),('1','1 2'),('1',''),('18','-')]:
            reject(lambda:request(raw,cap,order),'invalid cap or retained set')
        for invalid in (raw.replace(b'460',b''),raw.replace(b'120',b'?'),raw.replace(b'Quote A',b'Quote B')):
            reject(lambda:request(invalid,'1','1,2,3'),'bad input')
        compare(saved,b)
        print('PASS three order statuses, infeasible proposal and altered inputs.')
