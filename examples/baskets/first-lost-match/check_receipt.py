"""Exercise a failed proposal and a working one against the same visible source."""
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
    line=request(raw,'1,1,2,1','1,2,3')
    require(line=='2 1,2,3 1:10 1:01 2:00 1:00','flags')
    with TemporaryDirectory() as temp:
        d=Path(temp)
        exes=programs(d)
        prepare(d)
        b,rows=generate(line,raw,exes)
        meta=json.loads(b['review.json'])
        require(meta['verdict']=='possible_loss' and meta['earliest']==3 and meta['hypothetical_review']['include_first_hidden_line'] and
                meta['hypothetical_review']['visible_lines']==[1,2],'gap')
        replay(d,b,rows)
        saved=d/'saved'
        export(saved,b)
        compare(saved,generate(line,raw,exes)[0])
        reject(lambda:export(saved,b),'existing directory')
        other,ys=generate(request(raw,'1,1,1,1','1,2,3'),raw,exes)
        require(json.loads(other['review.json'])['verdict']=='stable','same flags new grouping')
        replay(d,other,ys)
        reject(lambda:compare(saved,other),'changed group')
        reject(lambda:compare(saved,generate(request(raw,'1,1,2,1','1,2'),raw,exes)[0]),'different subset')
        reject(lambda:compare(saved,generate(line,None,exes)[0]),'grid instead of sheet')
        for target,amount in [('1,2',1),('1,2,4',1),('-',0),('3,4',None),('2,1,3',3)]:
            copy,_=generate(request(raw,'1,1,2,1',target),raw,exes)
            require(json.loads(copy['review.json'])['earliest']==amount,'threshold '+target)
        for note,edited in [('price with same agreement',raw.replace(b'460',b'490')),
                            ('changed agreement',raw.replace(b'460',b'450')),
                            ('column identity',raw.replace(b'Quote D',b'Quote DD'))]:
            fresh,_=generate(request(edited,'1,1,2,1','1,2,3'),edited,exes)
            reject(lambda:compare(saved,fresh),note)
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for fields in [('1,1','1'),('1,1,1,1','best'),('1,1,1,1','1,1'),('1,1,1,2','1,5'),
                       ('1,1,1,0','1'),('1,1,1,1',''),('1,2,1,2','best 1:11')]:
            reject(lambda:request(raw,*fields),'invalid grouping or repeated slot')
        for invalid in (raw.replace(b'460',b''),raw.replace(b'320',b'?'),raw.replace(b'Quote A',b'Quote B')):
            reject(lambda:request(invalid,'1,1,1,1','1,2,3'),'bad public data')
        compare(saved,b)
        print('PASS failed copy, altered scope, edits and input controls.')
