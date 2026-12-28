"""Change candidate and wire data, bytes, proof texts, proof limits and receipt associations."""
from certify import generate,compare,export,request
from crosscheck import prepare,programs,replay,sources
from tempfile import TemporaryDirectory
from pathlib import Path
from verify import ROOT,common,require

def reject(f,*args):
    try:f(*args)
    except (ValueError,FileExistsError):return 1
    raise ValueError('Accepted a negative control '+str(args[0])[:100])

if __name__=='__main__':
    common()
    base=(ROOT/'silent.csv').read_bytes()
    bad=[b'',b'\xff',b'1'*33,base+b'\n',base+b'\textra',base+b'extra\n',base[::-1],
         base.replace(b'pair',b'PAIR'),base.replace(b'order',b'buyer'),base.replace(b',',b';'),
         base.replace(b'\n',b'\r'),base.replace(b'A',b'A,'),base.replace(b'A',b'I')]
    for value in [b'',b'7',b'761',b'67',b'K7',b'0K',b'77',b'-1',b'7 ',b'8K',b'7k']:
        bad.append(base.replace(b'76',value))
    for value in [b'',b'Z',b'AE',b'1',b'd',b' A',b'A ',b'\n']:
        bad.append(base.replace(b'A',value))
    rejected=sum(reject(request,s) for s in bad)
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=programs(d)
        prepare(d)
        cases=[]
        standalone=[]
        for label in ["extra-a","extra-h","silent","triple","first","check"]:
            raw=(ROOT/(label+'.csv')).read_bytes()
            ex=ROOT/'examples'/label
            files,rows=generate(raw,progs)
            compare(ex,files)
            standalone.append(files)
            cases+=rows
            print('MATCH exact input',label,rows[0]['weight'],flush=True)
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
            rejected+=reject(compare,ROOT/'examples'/('silent' if label!='silent' else 'extra-h'),files)
        for x in [base.replace(b'76',b'74'),base.removesuffix(b'\n'),
                  (ROOT/'check.csv').read_bytes(),(ROOT/'extra-h.csv').read_bytes()]:
            files,rows=generate(x,progs)
            rejected+=reject(compare,ROOT/'examples/silent',files)
        # Replay the complete set of six declarations in a single fresh module.
        # Compare each stand-alone source, including its proof body, before renaming.
        joined=sources(cases)
        for ext,marker in [('lean',b'\ntheorem case_'),('v',b'\nTheorem case_')]:
            name='Tables.'+ext
            header=joined[name].split(marker)[0]
            expected=header
            for i,item in enumerate(standalone):
                prefix,suffix=item[name].split(marker+b'0 ')
                require(prefix==header,'proof header')
                expected+=marker+str(i).encode()+b' '+suffix.rstrip(b'\n')
            require(expected+b'\n'==joined[name],'Proof mismatch in collected module')
        replay(d,joined,cases)
    print('PASS six complete receipts and',rejected,'rejections')
