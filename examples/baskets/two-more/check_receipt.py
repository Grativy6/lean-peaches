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
    bad=[b'',b'\xc0\xba',b'old,1\nnew,1,0,0',b'target,1\nold,1\nnew,1,0,0',b'x'*4097]
    first=b'old,1\nnew,0,0,1\ntarget,1'
    for field,bad_values in [(b'old,1',[b'old,01',b'old,-1',b'old, 1',b'old,257',b'old,1,2',b'old,1.0']),
             (b'new,0,0,1',[b'new,0,1',b'new,0,0,1,',b'new,0,,1',b'new,0,256,1',b'new,00,0,1',b'new,0,1,-1']),
             (b'target,1',[b'target,01',b'target,-1',b'target,257',b'target,1,1',b'target,1\n\n',b'target,1\nnote'])]:
        bad.extend(first.replace(field,x) for x in bad_values)
    bad.append(b'old'+b',0'*10+b'\nnew'+b',0'*12+b'\ntarget,0')
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        for label in ['desk','shared','short']:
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
            target,other=generate(raw.split(b'target,')[0]+(b'target,0' if label!='short' else b'target,1'),progs)
            require(other!=rows,'different request')
            rejected+=reject(compare,ex,target)
            temp=d/label
            export(temp,files)
            rejected+=reject(export,temp,files)
            compare(temp,files)
            rejected+=reject(compare,ROOT/'examples'/('desk' if label!='desk' else 'short'),files)
    print('PASS three exact input receipts and',rejected,'rejections')
