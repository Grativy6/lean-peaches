"""Check the full seventeen-line report, sample input binding and negative outcomes."""
from tempfile import TemporaryDirectory
from pathlib import Path
import json
from certify import ROOT,common,request,generate,compare,export,prepare,replay,programs,require

def reject(f,title):
    try:f()
    except (ValueError,FileExistsError):
        print('REJECT',title)
        return
    raise ValueError('unexpected success '+title)

if __name__=='__main__':
    common()
    small,big,copy,bad=[(ROOT/(k+'.tsv')).read_bytes() for k in ('review','seventeen','duplicate','conflict')]
    line=request(small)
    require(line=='audit 6 15,23,25 33 10 44 18 52 24 42 63','masks')
    with TemporaryDirectory() as temp:
        d=Path(temp);exes=programs(d);prepare(d)
        b,rows=generate(line,small,exes)
        m=json.loads(b['review.json'])
        require((m['status'],m['floor'],m['needed'],m['index'])==('fits',3,[1,10,12,18,20,24],list(range(1,7))),'projection')
        replay(d,b,rows)
        compare(ROOT/'examples/demo',b)
        saved=d/'result'
        export(saved,b)
        compare(saved,generate(line,small,exes)[0])
        reject(lambda:export(saved,b),'overwrite')
        reject(lambda:compare(saved,generate(line,None,exes)[0]),'missing sheet')
        reject(lambda:generate(line,copy,exes),'other sheet')
        reordered=small.splitlines()
        reordered[4],reordered[5]=reordered[5],reordered[4]
        changed=b'\n'.join(reordered)
        rep,_=generate(request(changed),changed,exes)
        require(json.loads(rep['review.json'])['status']=='fits','same outcome')
        reject(lambda:compare(saved,rep),'same verdict, different evidence positions')
        for desc,repl in [('renamed ID',(b'R1',b'Order')),('renamed rival',(b'\tF',b'\tOther'))]:
            src=small.replace(*repl)
            fresh=generate(line,src,exes)[0]
            for name in ('Invoice.lean','Invoice.v'):require(b[name]==fresh[name],'same formula')
            reject(lambda:compare(saved,fresh),desc)
        for field in ('response','needed','shared','area','gaps','index','floor','missing','conflict','status','rule_masks','match_masks'):
            edited=dict(m);edited[field]=None
            (saved/'review.json').write_bytes((json.dumps(edited,sort_keys=True,indent=2)+'\n').encode())
            reject(lambda:compare(saved,b),field)
            (saved/'review.json').write_bytes(b['review.json'])
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for src in [small.replace(b'\t1',b'\t3',1),small.replace(b'L1',b'R2'),small.replace(b'Kind',b'ID'),
                    small.replace(b'\tA\tB',b'\tA\tA'),small.replace(b'Line',b'Entry'),small.replace(b'L2',b' Name'),
                    small+b'\nshort',small+b' '*262145]:
            reject(lambda:request(src),'bad input')
        for req in ['audit 0 0,0','audit 3 -','audit 2 1,3','audit 3 1,2,4 7','audit 2 1,4',
                    'audit 18 1,2','audit 3 01,2','audit 2 1,2 4','audit 1 1 1\n',
                    'plan 2 1,2','audit 2 1,2 '+'1 '*321,'audit 1 '+','.join(['1']*64)]:
            reject(lambda:generate(req,None,exes),'bad or inapplicable request')
        for f,out,missing,conflict in [(copy,'missing',[20],[]),(bad,'conflict',[],[9]),
                                  (copy.rstrip(b'\n')+b'\nMatch\tNew\t0\t1\t0\t0\t0\t0','both',[20],[9])]:
            a,rs=generate(request(f),f,exes)
            rec=json.loads(a['review.json'])
            require((rec['status'],rec['missing'],rec['conflict'])==(out,missing,conflict),'wrong scope')
            replay(d,a,rs)
        boundary,br=generate(request(big),big,exes)
        compare(ROOT/'examples/seventeen',boundary)
        w=json.loads(boundary['review.json'])
        require(w['floor']==len(w['needed'])==136 and w['index']==list(range(1,137)) and w['status']=='fits',
                '136 separate receipts')
        replay(d,boundary,br)
        compare(saved,b)
        print('PASS five paired replays, all 136 row locations, altered files and mismatched inputs.')
