"""Check indexed schedules and changed inputs."""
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
    line=request(raw,'1','1,2,3')
    require(line=='count 4 1 1,2,3 0111 1011 1100 0011 0110','flags')
    with TemporaryDirectory() as temp:
        d=Path(temp)
        exes=programs(d)
        prepare(d)
        b,rows=generate(line,raw,exes,9)
        meta=json.loads(b['review.json'])
        require(meta['count']==25 and meta['first_quote_counts']==[0,0,5,12,8] and meta['checked_schedules']==[{'label':9,'order':[4,3,5,1,2]}],'global label nine')
        replay(d,b,rows)
        saved=d/'saved'
        export(saved,b)
        compare(saved,generate(line,raw,exes,9)[0])
        reject(lambda:export(saved,b),'existing directory')
        reject(lambda:compare(saved,generate(line,raw,exes,11)[0]),'another legal schedule')
        reject(lambda:compare(saved,generate(line,raw,exes)[0]),'default schedule')
        for z in [-1,25,True,1.5]:reject(lambda:generate(line,raw,exes,z),'invalid label')
        alt,y=generate(request(raw,'1','3,4'),raw,exes,9)
        require(json.loads(alt['review.json'])['count']==70,'alternate list')
        replay(d,alt,y)
        reject(lambda:compare(saved,alt),'retained set')
        nobody,ys=generate(request(raw,'2','1,2,3'),raw,exes)
        require(json.loads(nobody['review.json'])['count']==0,'pair review')
        replay(d,nobody,ys)
        reject(lambda:compare(saved,nobody),'cap')
        reject(lambda:compare(saved,generate(line,None,exes,9)[0]),'without sheet')
        for note,edited in [('amount same flag',raw.replace(b'460',b'490')),
                            ('changed flag',raw.replace(b'460',b'450')),
                            ('column identity',raw.replace(b'Quote A',b'Quote AA'))]:
            q=request(edited,'1','1,2,3')
            if note=='changed flag':
                reject(lambda:generate(q,edited,exes,9),'old label on the infeasible new sheet')
                fresh,_=generate(q,edited,exes)
                changed=json.loads(fresh['review.json'])
                require(changed['count']==0 and changed['status']=='extra','changed quote made A redundant')
            else:
                fresh,_=generate(q,edited,exes,9)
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
        print('PASS two positive endings, a zero count and rejected substitutions.')
