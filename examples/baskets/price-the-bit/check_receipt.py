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
    base=(ROOT/'river.csv').read_bytes()
    bad=[b'',b'\xff',b'1'*81,base+b'\n',base+b'\nextra',base[::-1],
         base.replace(b'high',b'next'),base.replace(b'next',b'high'),
         b'high,1,2\nnext,1',b'high,+1\nnext,-1']
    for value in [b'',b'1,',b',1',b'0001',b'01',b'1,,2',b'1\x00',b' 1',b'-1',
                  b'1 ',b'2501',b'--',b'2.0',b'2;3',b'2 3',b'4\r4',b'-,-']:
        bad.extend([b'high,'+value+b'\nnext,7',b'high,1\nnext,'+value])
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        prepare(d)
        for label in ["river","copper","next","odd","one-height","wrong"]:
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
            rejected+=reject(compare,ROOT/'examples'/('river' if label!='river' else 'odd'),files)
        for x in [base.replace(b'288',b'289'),base.replace(b'280',b'279')]:
            files,rows=generate(x,progs)
            rejected+=reject(compare,ROOT/'examples/river',files)
    print('PASS six exact input receipts and',rejected,'rejections')
