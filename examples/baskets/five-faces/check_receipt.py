"""Change answer order, bytes, proof texts, proof limits and receipt associations."""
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
    base=(ROOT/'bill.csv').read_bytes()
    bad=[b'',b'\xff',b'1'*81,base+b'\n',base+b'\textra',base+b'extra\n',base[::-1],
         base.replace(b'answers',b'questions'),base.replace(b'0101101',b'0011110'),
         base.replace(b'0101101\n',b''),base.replace(b'0011110\n',b'0011110,\n'),
         base+b'1111111',base.replace(b'\n',b'\r')]
    for value in [b'',b'2',b'00',b'\x00',b' ',b'+1',b',1',b'1 ',b'--',b'4\r4',b'~',b'1\n']:
        bad.extend([base.replace(b'0',value,1),base.replace(b'1',value,1)])
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        prepare(d)
        for label in ["bill","flip","shuffle","missing-zero","change","repeat-column"]:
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
            rejected+=reject(compare,ROOT/'examples'/('flip' if label!='flip' else 'bill'),files)
        for x in [base.replace(b'0011110',b'0011111'),base.removesuffix(b'\n'),
                  (ROOT/'shuffle.csv').read_bytes(), (ROOT/'flip.csv').read_bytes()]:
            files,rows=generate(x,progs)
            rejected+=reject(compare,ROOT/'examples/bill',files)
    print('PASS six complete receipts and',rejected,'rejections')
