"""Check the width, complete group list, challenge orders and pre-redacted input."""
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
    line=request(raw,'1','3,4')
    require(line=='groups 4 1 3,4 0111 1011 1100 0011 0110','flags')
    with TemporaryDirectory() as temp:
        d=Path(temp)
        exes=programs(d)
        prepare(d)
        b,rows=generate(line,raw,exes)
        meta=json.loads(b['review.json'])
        require(meta['status']=='ok' and meta['minimum_width']==2 and meta['computed_schedule_count']==70,'bounds')
        left,right=meta['requirements']
        require(left['at_least_one_earlier']==[1,2] and right['at_least_one_earlier']==[2,5],'clauses')
        require(left['order_missing_only_this_rule']==[5,4,1,2,3] and
                right['order_missing_only_this_rule']==[1,4,2,5,3],'counterorders')
        replay(d,b,rows)
        saved=d/'saved'
        export(saved,b)
        compare(saved,generate(line,raw,exes)[0])
        reject(lambda:export(saved,b),'existing directory')
        alt,y=generate(request(raw,'1','1,2,3'),raw,exes)
        require(json.loads(alt['review.json'])['minimum_width']==1,'width one')
        replay(d,alt,y)
        reject(lambda:compare(saved,alt),'changed ending')
        other,ys=generate(request(raw,'2','3,4'),raw,exes)
        require(json.loads(other['review.json'])['minimum_width'] is None,'no ending')
        replay(d,other,ys)
        reject(lambda:compare(saved,other),'cap')
        reject(lambda:compare(saved,generate(line,None,exes)[0]),'without sheet')
        for change in ['missing','member','test','order','width']:
            m=json.loads(b['review.json'])
            if change=='missing':m['requirements'].pop()
            if change=='member':m['requirements'][0]['at_least_one_earlier']=[1,5]
            if change=='test':m['requirements'][0]['private_items_by_member']['2']=[3]
            if change=='order':m['requirements'][0]['order_missing_only_this_rule']=[1,5,4,2,3]
            if change=='width':m['minimum_width']=1
            (saved/'review.json').write_text(json.dumps(m,indent=2,sort_keys=True)+'\n')
            reject(lambda:compare(saved,b),change)
            (saved/'review.json').write_bytes(b['review.json'])
        for note,edited in [('amount same flag',raw.replace(b'460',b'490')),
                            ('changed flag',raw.replace(b'460',b'450')),
                            ('column identity',raw.replace(b'Quote A',b'Quote AA'))]:
            fresh,_=generate(request(edited,'1','3,4'),edited,exes)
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
        print('PASS two widths, an impossible ending and altered handoffs.')
