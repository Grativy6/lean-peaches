"""Reject changed receipts without executing saved proofs. Check all four source pairs."""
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
    bad=[b'',b'\xc0\xba',b'x'*4097,b'width,2\nsizes,2\ndeadlines,2\ngroup,0']
    first=b'width,4\nsizes,1,4,10\ndeadlines,3,3,3\ngroup,1\nindex,2'
    for field,bad_values in [(b'width,4',[b'width,04',b'width,11',b'width, 4',b'width,4,2']),
        (b'sizes,1,4,10',[b'sizes,1,4',b'sizes,1,0,10',b'sizes,1,4,129',b'sizes,-1,4,10']),
        (b'deadlines,3,3,3',[b'deadlines,0,0',b'deadlines,0,0,10',b'deadlines,11,1,1',b'deadlines,0,-1,2']),
        (b'group,1',[b'group,0',b'group,3',b'group,-1',b'group,1,2']),
        (b'index,2',[b'index,4',b'index,00',b'index,2.0',b'index,2\n\n',b'index,2\nnote'])]:
        bad.extend(first.replace(field,x) for x in bad_values)
    bad.append(b'width,5\nsizes'+b',1'*11+b'\ndeadlines'+b',2'*11+b'\ngroup,0\nindex,0')
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        for label in ['desk','extra','never','priority']:
            raw=(ROOT/(label+'.csv')).read_bytes()
            ex=ROOT/'examples'/label
            files,rows=generate(raw,progs)
            compare(ex,files)
            with TemporaryDirectory() as t:
                m=Path(t)
                prepare(m)
                replay(m,files,rows)
            print('PASS receipt',label,rows[0]['status'])
            same,other=generate(raw.replace(b'\n',b'\r\n') if b'\r' not in raw else raw.replace(b'\r\n',b'\n'),progs)
            require(other==rows and same['Tables.lean']==files['Tables.lean'] and
                    same['Tables.v']==files['Tables.v'],'Newline identity')
            rejected+=reject(compare,ex,same)
            for key in files:
                changed=dict(files)
                changed[key]+=b' '
                rejected+=reject(compare,ex,changed)
            target,other=generate(raw.split(b'index,')[0]+b'index,0',progs)
            require(other!=rows,'different request')
            rejected+=reject(compare,ex,target)
            temp=d/label
            export(temp,files)
            rejected+=reject(export,temp,files)
            compare(temp,files)
            rejected+=reject(compare,ROOT/'examples'/('desk' if label!='desk' else 'priority'),files)
    print('PASS four exact input receipts and',rejected,'rejections')
