"""Reject changed receipts without executing saved proofs. Check all three source pairs."""
from certify import generate,compare,export,request
from crosscheck import programs,prepare,replay
from tempfile import TemporaryDirectory
from pathlib import Path
from verify import ROOT,common,require

def reject(f,*args):
    try:f(*args)
    except (ValueError,FileExistsError):return 1
    raise ValueError("Accepted a negative control")

if __name__=='__main__':
    common()
    bad=[b'',b'\xc0\xba',b'old,00\nnew,0,0',b'old,1\nnew,0,-1',b'old,1\nnew,+1,0',b'old,1\nnew,0',
         b'old,1\nnew,01,0',b'old,0\nnew,0,0\n\n',b'old,0\nnew,0,0\nnote',b'new,0,0\nold,0',
         b'old,0\rnew,0,0',b'old,1\nnew,0,0,',b'old, 1\nnew,1,0',b'old,257\nnew,256,1',
         b'old,256\nnew,256,1',b'old,0\nnew,0.0,0',b'x'*4097,b'old'+b',0'*10+b'\nnew'+b',0'*11]
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        for label in ['dust','copy','short']:
            raw=(ROOT/(label+'.csv')).read_bytes()
            ex=ROOT/'examples'/label
            files,rows=generate(raw,progs)
            compare(ex,files)
            with TemporaryDirectory() as t:
                m=Path(t)
                prepare(m)
                replay(m,files,rows)
            print('PASS receipt',label,rows[0]['response'])
            same,other=generate(raw.replace(b'\n',b'\r\n') if b'\r' not in raw else raw.replace(b'\r\n',b'\n'),progs)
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
            rejected+=reject(compare,ROOT/'examples'/('dust' if label!='dust' else 'short'),files)
    print('PASS three exact input receipts and',rejected,'rejections')
