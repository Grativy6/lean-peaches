"""Change counts, bytes, proof texts, proof limits and receipt associations."""
from certify import generate,compare,export,request
from crosscheck import prepare,programs,replay
from tempfile import TemporaryDirectory
from pathlib import Path
from verify import ROOT,common,require

def reject(f,*args):
    try:f(*args)
    except (ValueError,FileExistsError):return 1
    raise ValueError('Accepted a negative control '+str(args[0])[:100])

if __name__=='__main__':
    common()
    base=(ROOT/'seventeen.csv').read_bytes()
    bad=[b'',b'\xc0\xba',b'x'*513,base+b'\n',base+b'\nextra',base[::-1],
         base.replace(b'stock',b'slips'),base.replace(b'slips',b'stock'),
         b'stock,0\nslips,'+b'1,'*30+b'1',b'stock,513\nslips,-',b'stock,00\nslips,-']
    for value in [b'',b'1,',b',1',b'0001',b'01',b'1,,2',b'1\x00',b' 1',b'-1',
                  b'1 ',b'999',b'--',b'2.0',b'2;3',b'2 3',b'4\r4',b'-,-']:
        bad.extend([b'stock,'+value+b'\nslips,-',b'stock,1\nslips,'+value])
    bad.extend([b'stock,-\nslips,2',b'stock,0\nslips,0',b'stock,1\nslips,321'])
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        prepare(d)
        for label in ["seventeen","enough","copper","olive","river","hill","overlap","missing"]:
            raw=(ROOT/(label+'.csv')).read_bytes()
            ex=ROOT/'examples'/label
            files,rows=generate(raw,progs)
            compare(ex,files)
            replay(d,files,rows)
            print('PASS receipt',label,rows[0]['status'],flush=True)
            same,other=generate(raw.replace(b'\n',b'\r\n'),progs)
            require(other==rows and same['Tables.lean']==files['Tables.lean'] and
                    same['Tables.v']==files['Tables.v'],'Newline identity')
            rejected+=reject(compare,ex,same)
            for key in files:
                changed=dict(files)
                changed[key]+=b' '
                rejected+=reject(compare,ex,changed)
            temp=d/label
            export(temp,files)
            rejected+=reject(export,temp,files)
            compare(temp,files)
            rejected+=reject(compare,ROOT/'examples'/('seventeen' if label!='seventeen' else 'enough'),files)
        changed,answer=generate(base.replace(b'stock,17',b'stock,23'),progs)
        require(answer[0]['ready'],'stock correction')
        rejected+=reject(compare,ROOT/'examples/seventeen',changed)
        demo=ROOT/'examples/overlap'
        raw=(ROOT/'overlap.csv').read_bytes()
        before,rows=generate(raw,progs)
        other,after=generate(raw.replace(b'2,2,3',b'3,2,2',1),progs)
        require(rows[0]['odd']==after[0]['odd'] and other['Tables.lean']!=before['Tables.lean']
                and other['Tables.v']!=before['Tables.v'],'original order')
        rejected+=reject(compare,demo,other)
    print('PASS eight exact input receipts and',rejected,'rejections')
