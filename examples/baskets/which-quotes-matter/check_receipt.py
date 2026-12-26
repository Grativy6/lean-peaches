"""Exercise a failed proposal and a working one against the same visible source."""
from tempfile import TemporaryDirectory
from pathlib import Path
import json
from certify import ROOT,common,request,generate,compare,export,prepare,replay,build,require,parse

def reject(f,title):
    try:f()
    except (ValueError,FileExistsError):
        print('REJECT',title)
        return
    raise ValueError('unexpected success '+title)

if __name__=='__main__':
    common()
    raw=(ROOT/'visible.tsv').read_bytes()
    line=request(raw,'1,1,1,2','1,2')
    require(line=='2 1,2 1:10 1:01 1:11 2:10','flags')
    with TemporaryDirectory() as temp:
        d=Path(temp)
        exes=[build(d,v) for v in (0,3)]
        prepare(d)
        b,rows=generate(line,raw,exes)
        meta=json.loads(b['copy.json'])
        require(meta['verdict']=='gap' and meta['minimum_size']==3 and
                meta['hypothetical_review']['visible_lines']==[2],'gap')
        replay(d,b,rows)
        saved=d/'saved'
        export(saved,b)
        compare(saved,generate(line,raw,exes)[0])
        reject(lambda:export(saved,b),'existing directory')
        other,ys=generate(request(raw,'1,1,1,1','1,2'),raw,exes)
        require(json.loads(other['copy.json'])['verdict']=='smallest','same flags new grouping')
        replay(d,other,ys)
        reject(lambda:compare(saved,other),'changed group')
        reject(lambda:compare(saved,generate(request(raw,'1,1,1,2','1,2,4'),raw,exes)[0]),'different subset')
        reject(lambda:compare(saved,generate(line,None,exes)[0]),'grid instead of sheet')
        for note,edited in [('price with same agreement',raw.replace(b'480',b'490')),
                            ('changed agreement',raw.replace(b'480',b'450')),
                            ('column identity',raw.replace(b'Quote D',b'Quote DD'))]:
            fresh,_=generate(request(edited,'1,1,1,2','1,2'),edited,exes)
            reject(lambda:compare(saved,fresh),note)
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for fields in [('1,1','best'),('1,1,1,1','1,1'),('1,1,1,2','1,5'),
                       ('1,1,1,0','1'),('1,1,1,1',''),('1,2,1,2','best 1:11')]:
            reject(lambda:request(raw,*fields),'invalid grouping or repeated slot')
        for invalid in (raw.replace(b'460',b''),raw.replace(b'320',b'?'),raw.replace(b'Quote A',b'Quote B')):
            reject(lambda:request(invalid,'1,1,1,1','best'),'bad public data')
        compare(saved,b)
        print('PASS failed copy, repaired scope, edits and input controls.')
