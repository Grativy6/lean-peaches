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
    base=(ROOT/'middle.csv').read_bytes()
    bad=[b'',b'\xff',b'1'*81,base+b'\n',base+b'\textra',base+b'extra\n',base[::-1],
         base.replace(b'cap',b'total'),base.replace(b'total',b'cap'),
         b'cap,1,2\ntotal,1',b'cap,+1\ntotal,-1']
    for value in [b'',b'1,',b',1',b'0001',b'01',b'1,,2',b'1\x00',b' 1',b'-1',
                  b'1 ',b'2501',b'--',b'2.0',b'2;3',b'2 3',b'4\r4',b'-,-']:
        bad.extend([b'cap,'+value+b'\ntotal,7',b'cap,1\ntotal,'+value])
    bad.append(b'cap,1\ntotal,1301')
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        prepare(d)
        for label in ["middle","wrong","zero","seventeen","floor","lost","second"]:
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
            rejected+=reject(compare,ROOT/'examples'/('middle' if label!='middle' else 'zero'),files)
        for x in [base.replace(b'512',b'511'),base.replace(b'42',b'41')]:
            files,rows=generate(x,progs)
            rejected+=reject(compare,ROOT/'examples/middle',files)
        wrong,rows=generate((ROOT/'lost.csv').read_bytes(),progs)
        require(not rows[0]['ok'],'a new family should exclude 595')
        rejected+=reject(compare,ROOT/'examples/floor',wrong)
    print('PASS seven exact input receipts and',rejected,'rejections')
