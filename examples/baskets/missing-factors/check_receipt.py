"""Check neighboring logs and changed inputs."""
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
    line=request(raw,'1','4,5','1')
    require(line=='swap 4 1 4,5 1 0111 1011 1100 0011 0110','flags')
    with TemporaryDirectory() as temp:
        d=Path(temp)
        exes=programs(d)
        prepare(d)
        b,rows=generate(line,raw,exes)
        meta=json.loads(b['review.json'])
        require(meta['common_product_at_change']==30 and
            [v['count'] for v in meta['logs']]==[15,10],'totals')
        ids=[v['removable_quote_ids'][1] for v in meta['logs']]
        require(ids==[[1,5],[1,2,4]],'membership')
        replay(d,b,rows)
        saved=d/'saved'
        export(saved,b)
        compare(saved,generate(line,raw,exes)[0])
        reject(lambda:export(saved,b),'existing directory')
        reject(lambda:compare(saved,generate(request(raw,'1','4,5'),raw,exes)[0]),'no swap')
        reject(lambda:compare(saved,generate(request(raw,'1','5,4','1'),raw,exes)[0]),'reversed')
        for k in ['-1','0','2','01','1 2']:reject(lambda:request(raw,'1','4,5',k),'invalid position')
        other,ys=generate(request(raw,'2','4,5','1'),raw,exes)
        require([v['count'] for v in json.loads(other['review.json'])['logs']]==[0,0],'pair review')
        replay(d,other,ys)
        reject(lambda:compare(saved,other),'new cap')
        reject(lambda:compare(saved,generate(line,None,exes)[0]),'without source')
        forged=json.loads(b['review.json'])
        forged['logs'][0]['removable_quote_ids'][1]=[1,2]
        (saved/'review.json').write_text(json.dumps(forged,indent=2,sort_keys=True)+'\n')
        reject(lambda:compare(saved,b),'same count and changed member')
        (saved/'review.json').write_bytes(b['review.json'])
        for note,edited in [('amount same flag',raw.replace(b'460',b'490')),
                            ('changed flag',raw.replace(b'460',b'450')),
                            ('column identity',raw.replace(b'Quote A',b'Quote AA'))]:
            fresh,_=generate(request(edited,'1','4,5','1'),edited,exes)
            reject(lambda:compare(saved,fresh),note)
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for cap,order in [('1','5,5'),('1','0'),('1','6'),('00','1'),('1','1 2'),('1',''),('18','-')]:
            reject(lambda:request(raw,cap,order),'invalid cap or omissions')
        for invalid in (raw.replace(b'460',b''),raw.replace(b'120',b'?'),raw.replace(b'Quote A',b'Quote B')):
            reject(lambda:request(invalid,'1','4,5'),'bad input')
        compare(saved,b)
        print('PASS neighboring orders, named removals, a zero count and rejected substitutions.')
