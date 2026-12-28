"""Check worksheet bindings, minimum-recheck settings, impossible targets and budget shortfalls."""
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
    five,repeat,left,right,rng,empty=[(ROOT/(k+'.tsv')).read_bytes() for k in ('five','repeat','onlytwo','onlyseven','range','none')]
    line=request(five,'4','7','1','2')
    require(line=='test 4 7 1 2 0,0,1,5,5','projection')
    with TemporaryDirectory() as temp:
        d=Path(temp);exes=programs(d);prepare(d)
        b,rows=generate(line,exes,five)
        m=json.loads(b['review.json'])
        require(m['locks']==[1,1,0,1,1] and m['full'] and m['copies']==1,'unique setting')
        compare(ROOT/'examples/demo',b)
        replay(d,b,rows)
        saved=d/'result'
        export(saved,b)
        compare(saved,generate(line,exes,five)[0])
        reject(lambda:export(saved,b),'overwrite')
        reject(lambda:compare(saved,generate(line,exes)[0]),'missing sheet')
        reject(lambda:generate(line,exes,repeat),'other labels')
        reject(lambda:compare(saved,generate(request(five,'4','7','1','3'),exes,five)[0]),'same witness different cap')
        renamed=five.replace(b'Row 1',b'North')
        fresh=generate(line,exes,renamed)[0]
        for f in ('Invoice.lean','Invoice.v'):require(b[f]==fresh[f],'unchanged proposition')
        reject(lambda:compare(saved,fresh),'same types new ID')
        for field in ('response','full','bad','missing','spare','counts','copies','rare_id','two','seven','nine','locks','status','used_old','used_new','addition_cap','recheck_cap'):
            edited=dict(m);edited[field]=None
            (saved/'review.json').write_bytes((json.dumps(edited,sort_keys=True,indent=2)+'\n').encode())
            reject(lambda:compare(saved,b),field)
            (saved/'review.json').write_bytes(b['review.json'])
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for x in [five.replace(b'Row 1',b'Row 2'),five.replace(b'Row 5',b''),five.replace(b'ID',b'Kind'),
                  five.replace(b'Row 4',b' West'),five.replace(b'\t1',b'\t9',1),
                  five.replace(b'ID\tType',b'ID\tType\tLocked'),five+b'\nshort',five+b' '*262145]:
            reject(lambda:request(x,'4','7','1','2'),'bad sheet')
        for req in ['test 4 6 0 0 -','test 3 7 0 0 5','test 137 2 1 1 -','test 4 2 321 0 -',
                    'test 1 2 1 1 1,','test 0 2 1 0 １','test 1 7 2 1 00,0',
                    'test 3 7 1 2 0,0,4,4\n','audit 3 usable 1','test 1 7 0 0 '+','.join(['1']*321)]:
            reject(lambda:generate(req,exes),'bad request')
        for raw,k,z,p,a,status,full in [(repeat,4,7,1,2,'absent',False),
                (left,5,2,4,0,'fits',False),(right,5,7,2,2,'fits',False),
                (rng,6,7,2,4,'fits',True),(rng,6,7,2,2,'over',True),
                (empty,3,2,4,3,'absent',False)]:
            cf,cs=generate(request(raw,*map(str,(k,z,p,a))),exes,raw)
            r=json.loads(cf['review.json'])
            require(r['status']==status and r['full']==full,'verdict')
            if raw==repeat:compare(ROOT/'examples/control',cf)
            if raw==rng and status=='fits':
                require(r['first']==1 and r['last']==2 and r['used_new']==4,'both cheapest splits')
            replay(d,cf,cs)
            print('PASS',k,z,r['observations'],r['response'],flush=True)
        compare(saved,b)
        print('PASS all seven fixture replays and record controls.')
