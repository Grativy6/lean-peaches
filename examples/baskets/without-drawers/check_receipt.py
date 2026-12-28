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
    first=(ROOT/'first.csv').read_bytes()
    bad=[b'',b'\xc0\xba',b'x'*513,first+b'\n',first+b'\nextra',first[::-1],
         first.replace(b'first',b'second'),first.replace(b'second',b'first'),
         b'first,'+b'1,'*21+b'1\nsecond,1',b'first,'+b'1,'*19+b'1\nsecond,-']
    for value in [b'',b'0',b'1,',b',1',b'0001',b'01',b'1,,2',b'1\x00',b' 1',b'-1',
                  b'1 ',b'129',b'--',b'2.0',b'2;3',b'2 3',b'4\r4',b'-,-']:
        bad.extend([b'first,'+value+b'\nsecond,-',b'first,-\nsecond,'+value])
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        for label in ["first","scaled","mixed","north","two-extra","tie-a","seventeen"]:
            raw=(ROOT/(label+'.csv')).read_bytes()
            ex=ROOT/'examples'/label
            files,rows=generate(raw,progs)
            compare(ex,files)
            with TemporaryDirectory() as td2:
                m=Path(td2)
                prepare(m)
                replay(m,files,rows)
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
            rejected+=reject(compare,ROOT/'examples'/('scaled' if label!='scaled' else 'first'),files)
        # Same mathematical bags but the original invoice order must stay bound.
        demo=ROOT/'examples/mixed'
        raw=(ROOT/'mixed.csv').read_bytes()
        before,rows=generate(raw,progs)
        other,after=generate(raw.replace(b'6,4,2',b'2,4,6',1),progs)
        require(rows[0]['shape']==after[0]['shape'] and other['Tables.lean']!=before['Tables.lean']
                and other['Tables.v']!=before['Tables.v'],'original order')
        rejected+=reject(compare,demo,other)
    print('PASS seven exact input receipts and',rejected,'rejections')
