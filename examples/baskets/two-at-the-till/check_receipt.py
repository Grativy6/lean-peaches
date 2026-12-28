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
    base=(ROOT/'two-yes.csv').read_bytes()
    bad=[b'',b'\xff',b'1'*81,base+b'\n',base+b'\textra',base+b'extra\n',base[::-1],
         base.replace(b'lines',b'total'),base.replace(b'pair',b'line'),
         base.replace(b'6,7',b'7,6'),base.replace(b'6,7',b'6,6'),base.replace(b'6,7',b'6,8'),
         base.replace(b'6,7',b'0,7'),base.replace(b'6,7',b'6,,7'),base.replace(b'lines,7',b'lines,9')]
    for value in [b'',b'1,',b',1',b'0001',b'01',b'1,,2',b'1\x00',b' 1',b'-1',
                  b'1 ',b'100',b'--',b'2.0',b'2;3',b'2 3',b'4\r4',b'-,-']:
        bad.extend([base.replace(b'42',value),base.replace(b'6,7',value+b',7')])
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        prepare(d)
        for label in ["two-yes","balanced","one-away","exception","large","wrong"]:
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
            rejected+=reject(compare,ROOT/'examples'/('balanced' if label!='balanced' else 'two-yes'),files)
        for x in [base.replace(b'6,7',b'1,2'),base.replace(b'42',b'40'),base.replace(b'lines,7',b'lines,8')]:
            files,rows=generate(x,progs)
            rejected+=reject(compare,ROOT/'examples/two-yes',files)
    print('PASS six complete receipts and',rejected,'rejections')
