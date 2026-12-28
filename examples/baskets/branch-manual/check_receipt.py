"""Reject changed receipts without executing saved proofs. Check all five source pairs."""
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
    first=b'allowance,5\nsite-a,2,3,3,3\nsite-b,3,3,5'
    bad=[b'',b'\xc0\xba',b'x'*4097,b'allowance,5\nsite-a,3,3,5',first+b'\n\n',first+b'\nextra']
    for field,bad_values in [(b'allowance,5',[b'allowance,05',b'allowance,11',b'allowance, 5',b'allowance,4',b'allowance,3']),
        (b'site-a,2,3,3,3',[b'site-b,3,3,5',b'site-a,1,5,5',b'site-a,0,11',b'site-a,3,3,05',b'site-a,3,3,,5']),
        (b'site-b,3,3,5',[b'site-b,',b'site-b,3,3,4',b'site-b,2,-9',b'site-b,11,',b'site-b,11  ',b'site-b,2.5,8.5'])]:
        bad.extend(first.replace(field,x) for x in bad_values)
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        for label in ['lamp','transfer','seventeen','tie','refusal']:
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
            info=raw.decode().splitlines()
            info[1]='site-a,'+','.join(reversed(info[1].split(',')[1:]))
            target,other=generate(('\n'.join(info)+'\n').encode(),progs)
            require(other!=rows,'different request')
            rejected+=reject(compare,ex,target)
            temp=d/label
            export(temp,files)
            rejected+=reject(export,temp,files)
            compare(temp,files)
            rejected+=reject(compare,ROOT/'examples'/('lamp' if label!='lamp' else 'tie'),files)
    print('PASS five exact input receipts and',rejected,'rejections')
