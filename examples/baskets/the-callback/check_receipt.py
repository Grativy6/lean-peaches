"""Change candidate and wire data, bytes, proof texts, proof limits and receipt associations."""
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
    base=(ROOT/'three.csv').read_bytes()
    bad=[b'',b'\xff',b'1'*33,base+b'\n',base+b'\textra',base+b'extra\n',base[::-1],
         base.replace(b'wire',b'WIRE'),base.replace(b'wire',b'bits'),
         base.replace(b'wire',b'wire,'),base.replace(b'\n',b'\r')]
    for value in [b'',b'0110110',b'011011000',b'01101 00',b'011011,0',b'011011\x000',
                  b'-1101100',b'01101102',b'01101100 ',b'0110110\n0',b'0110110\r0']:
        bad.append(base.replace(b'01101100',value))
    for value in [b'',b'BEFORE',b'after',b'plain',b'received',b'before ',b' before',b'\n']:
        bad.append(base.replace(b'wire',value))
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        prepare(d)
        for label in ["three","double","one","clean","repaired","outside"]:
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
            rejected+=reject(compare,ROOT/'examples'/('three' if label!='three' else 'double'),files)
        for x in [base.replace(b'01101100',b'01101101'),base.removesuffix(b'\n'),
                  (ROOT/'clean.csv').read_bytes(),(ROOT/'double.csv').read_bytes()]:
            files,rows=generate(x,progs)
            rejected+=reject(compare,ROOT/'examples/three',files)
    print('PASS six complete receipts and',rejected,'rejections')
