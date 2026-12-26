"""Test two endings and a changed route to the same list."""
from tempfile import TemporaryDirectory
from pathlib import Path
import json
from certify import ROOT,common,request,generate,compare,export,prepare,replay,build,require

def reject(f,title):
    try:f()
    except (ValueError,FileExistsError):
        print('REJECT',title)
        return
    raise ValueError('unexpected success '+title)

if __name__=='__main__':
    common()
    raw=(ROOT/'visible.tsv').read_bytes()
    line=request(raw,'1','4,1,2,3')
    require(line=='run 4 1 4,1,2,3 0011 0101 0110 1001','flags')
    with TemporaryDirectory() as temp:
        d=Path(temp)
        exes=[build(d,k) for k in (0,3)]
        prepare(d)
        b,rows=generate(line,raw,exes)
        meta=json.loads(b['review.json'])
        require(meta['computed']=={'excess':1,'minimum_size':2,'orders':[
                {'keep':[1,2,3],'count':8},{'keep':[3,4],'count':16}]},'ordering')
        replay(d,b,rows)
        saved=d/'saved'
        export(saved,b)
        compare(saved,generate(line,raw,exes)[0])
        reject(lambda:export(saved,b),'existing directory')
        alt,_=generate(request(raw,'1','4,3,2,1'),raw,exes)
        for name in ['Invoice.lean','Invoice.v']:require(b[name]==alt[name],'same answer should replay the same theorem')
        reject(lambda:compare(saved,alt),'changed schedule with identical proof sources')
        other,ys=generate(request(raw,'2','4,1,2,3'),raw,exes)
        require(json.loads(other['review.json'])['computed']['minimum_size']==4,'larger cap')
        replay(d,other,ys)
        reject(lambda:compare(saved,other),'changed cap')
        reject(lambda:compare(saved,generate(request(raw,'1','1,2,3,4'),raw,exes)[0]),'changed terminal list')
        reject(lambda:compare(saved,generate(line,None,exes)[0]),'flags instead of sheet')
        for note,edited in [('price with same flag',raw.replace(b'460',b'490')),
                            ('changed match',raw.replace(b'460',b'450')),
                            ('column identity',raw.replace(b'Quote D',b'Quote DD'))]:
            fresh,_=generate(request(edited,'1','4,1,2,3'),edited,exes)
            reject(lambda:compare(saved,fresh),note)
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for cap,schedule in [('0','1'),('1','1,2,3,3'),('1','1,2,3,5'),('02','1,2,3,4'),
                             ('18','1,2,3,4'),('1 2','1,2,3,4'),('1',' 1,2,3,4')]:
            reject(lambda:request(raw,cap,schedule),'invalid cap or order')
        for invalid in (raw.replace(b'460',b''),raw.replace(b'320',b'?'),raw.replace(b'Quote A',b'Quote B')):
            reject(lambda:request(invalid,'1','4,1,2,3'),'bad input')
        compare(saved,b)
        print('PASS two caps, another order for the same result, input edits and invalid requests.')
