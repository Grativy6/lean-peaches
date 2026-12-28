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
    bad=[b'',b'\xc0\xba',b'x'*4097,b'width,1\nread,0',b'width,0\nread,0\nwords,0',
         b'width,2\nread,2\nwords,00\n\n',b'width,2\nread,2\nwords,00\nbad,01',
         b'width,1\nread,1\n'+b'words,1\n'*8,b'width,1\nread,1\nwords,'+b'1,'*16+b'1',
         b'width,1\nread,1\n'+(b'words,'+b'1,'*13+b'1\n')*3]
    first=b'width,3\nread,2\nwords,011,001\nwords,110'
    for field,bad_values in [(b'width,3',[b'width,03',b'width,8',b'width, 3',b'width,3,2']),
        (b'read,2',[b'read,02',b'read,4',b'read,20',b'read,-1']),
        (b'words,110',[b'words,',b'words,1110',b'words,--',b'words,101,',b'words,11',b'words,112',
                    b'words,011\njunk',b'words,1 0',b'words,-',b'words,111;000'])]:
        bad.extend(first.replace(field,x) for x in bad_values)
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        for label in ['desk','even','room','short']:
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
            target,other=generate(raw.replace(b'read,3',b'read,4').replace(b'read,2',b'read,3'),progs)
            require(other!=rows,'different request')
            rejected+=reject(compare,ex,target)
            temp=d/label
            export(temp,files)
            rejected+=reject(export,temp,files)
            compare(temp,files)
            rejected+=reject(compare,ROOT/'examples'/('desk' if label!='desk' else 'even'),files)
    print('PASS four exact input receipts and',rejected,'rejections')
