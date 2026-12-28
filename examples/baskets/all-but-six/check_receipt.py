"""Verify two complete and three partial exercises and record identity across modes."""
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
    four,five,repeat,six=[(ROOT/(k+'.tsv')).read_bytes() for k in ('four','five','repeat','six')]
    line=request(five,'4','usable')
    require(line=='cover 4 usable 0,0,1,5,5','projection')
    with TemporaryDirectory() as temp:
        d=Path(temp);exes=programs(d);prepare(d)
        b,rows=generate(line,exes,five)
        m=json.loads(b['review.json'])
        require(m['absent']==[6] and m['full'] and len(m['cases'])==15,'full table')
        compare(ROOT/'examples/demo',b)
        replay(d,b,rows)
        saved=d/'result'
        export(saved,b)
        compare(saved,generate(line,exes,five)[0])
        reject(lambda:export(saved,b),'overwrite')
        reject(lambda:compare(saved,generate(line,exes)[0]),'missing sheet')
        reject(lambda:generate(line,exes,repeat),'other labels')
        reject(lambda:compare(saved,generate(request(five,'4','advertised'),exes,five)[0]),'same coverage different cap')
        renamed=five.replace(b'Row 1',b'North')
        fresh=generate(line,exes,renamed)[0]
        for f in ('Invoice.lean','Invoice.v'):require(b[f]==fresh[f],'unchanged proposition')
        reject(lambda:compare(saved,fresh),'same types new ID')
        for field in ('response','full','absent','cases','mode','required','observations','warning_bits'):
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
            reject(lambda:request(x,'4','usable'),'bad sheet')
        for req in ['cover 4 demo -','cover 3 usable 5','cover 8 usable -','cover 3 usable 1,1,1,1,1,1,1',
                    'cover 1 advertised 1,','cover 0 advertised １','cover 1 advertised 00,0',
                    'cover 3 usable 0,0,4,4\n','audit 3 usable 1']:
            reject(lambda:generate(req,exes),'bad request')
        for raw,k,mode,absent in [(four,'3','usable',[2,3,6,7]),(four,'3','advertised',[6]),
                    (repeat,'4','usable',[2,6,7]),(six,'5','usable',[6,7])]:
            cf,cs=generate(request(raw,k,mode),exes,raw)
            r=json.loads(cf['review.json'])
            require(r['absent']==absent,(r['absent'],absent))
            if raw==four and mode=='usable':compare(ROOT/'examples/control',cf)
            replay(d,cf,cs)
            print('PASS',k,mode,r['observations'],'absent',absent,flush=True)
        compare(saved,b)
        print('PASS all five fixture replays and record controls.')
