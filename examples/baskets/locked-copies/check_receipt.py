"""Record binding, protected duplicates, match-file translation and negative receipts."""
from tempfile import TemporaryDirectory
from pathlib import Path
from certify import *
def reject(f,title):
    try:f()
    except (ValueError,FileExistsError):
        print('REJECT',title)
        return
    raise ValueError('unexpected success '+title)

if __name__=='__main__':
    common()
    small,source,bad,big,base=[(ROOT/(k+'.tsv')).read_bytes() for k in ('review','duplicate','conflict','seventeen','baseline')]
    line,_=request(small,'1','1','4')
    require(line=='audit 4 1 1 1,1,2,0 1100','summary')
    with TemporaryDirectory() as temp:
        d=Path(temp);exes=programs(d);prior=build(d,3,'rows');prepare(d)
        b,rows=generate(line,exes,small,'records')
        m=json.loads(b['review.json'])
        require(m['plan']==[1,1,2,3,4] and m['max_new']==m['min_new']==1,'locked plan')
        compare(ROOT/'examples/demo',b)
        replay(d,b,rows)
        saved=d/'result'
        export(saved,b)
        compare(saved,generate(line,exes,small,'records')[0])
        reject(lambda:export(saved,b),'overwrite')
        reject(lambda:compare(saved,generate(line,exes)[0]),'missing sheet')
        reject(lambda:generate(line,exes,base,'records'),'different schema')
        reject(lambda:compare(saved,generate(line.replace('4 1 1','4 2 1'),exes,small,'records')[0]),'same plan bigger allowance')
        reject(lambda:generate(line.replace('1100','1000'),exes,small,'records'),'unlock a duplicate')
        renamed=small.replace(b'North',b'N')
        fresh=generate(line,exes,renamed,'records')[0]
        for f in ('Invoice.lean','Invoice.v'):require(b[f]==fresh[f],'unchanged predicate')
        reject(lambda:compare(saved,fresh),'same types new ID')
        for field in ('response','bad','missing','gaps','free','plan','score','locks','locked',
                      'min_old','min_new','max_new','total','required','used_old','used_new','observations'):
            edited=dict(m);edited[field]=None
            (saved/'review.json').write_bytes((json.dumps(edited,sort_keys=True,indent=2)+'\n').encode())
            reject(lambda:compare(saved,b),field)
            (saved/'review.json').write_bytes(b['review.json'])
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for x in [small.replace(b'North',b'South'),small.replace(b'South',b''),small.replace(b'ID',b'Kind'),
                  small.replace(b'West',b' West'),small.replace(b'1',b'9',1),small.replace(b'0',b'2',1),
                  small+b'\nshort',small+b' '*262145]:
            reject(lambda:request(x,'1','1','4'),'bad input')
        for req in ['audit 0 0 0 0 1,0','audit 3 1 1 - 0','audit 3 1 1 3 -','audit 3 0 0 0 2',
                    'audit 137 1 1 - -','audit 3 321 1 - -','audit 0 0 321 - -','audit 1 1 1 01 1',
                    'audit 1 0 0 2 0\n','audit 2 1 2 '+names([1]*321)+' '+'0'*321]:
            reject(lambda:generate(req,exes),'bad request')
        def linked(f,locks,p,a):
            q,x=request(f,p,a,locks=locks)
            return generate(q,exes,f,x['mode'],prior)
        joined,js=linked(source,'01011011','1','0')
        report=json.loads(joined['review.json'])
        require(report['score']==2 and report['missing']==[5] and report['min_new']==1,'locked slots')
        require(report['visible_source']['previous_report']=='missing','prior status')
        compare(ROOT/'examples/bridge',joined)
        replay(d,joined,js)
        for f,locks,p,a,past,status in [(source,'01010011','1','0','missing',0),
                (bad,'000000001','1','1','conflict',1),(base,'11111111','0','0','fits',0)]:
            cf,cs=linked(f,locks,p,a)
            v=json.loads(cf['review.json'])
            require(v['score']==status and v['visible_source']['previous_report']==past,'crossing')
            replay(d,cf,cs)
        reject(lambda:compare(ROOT/'examples/bridge',linked(source,'01010011','1','0')[0]),'change in declared locks')
        reject(lambda:linked(source,'0','0','0'),'wrong lock length')
        reject(lambda:linked(source,'0000000x','1','1'),'wrong lock bit')
        z,_=linked(big,'1'*136,'0','0')
        u=json.loads(z['review.json'])
        require(u['required']==136 and u['observations']==list(range(1,137)) and u['total']==0,'large translation')
        compare(saved,b)
        print('PASS five replays, full projection, input binding, labels and locks.')
