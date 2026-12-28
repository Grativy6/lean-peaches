"""Challenge the original checklist, batch, components, canonical order and example proofs."""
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
    tri,blue,gold=[(ROOT/(k+'.tsv')).read_bytes() for k in ('triangle','blue','gold')]
    line=request(tri);order='1,4,3,2'
    require(line=='impact 3 7 3 5 6' and request(blue)=='impact 5 15 10 13 20 24' and
            request(gold)=='impact 5 31 11 13 18 20 24','flags')
    with TemporaryDirectory() as temp:
        d=Path(temp);exes=programs(d);prepare(d)
        b,rows=generate(line,tri,exes,order)
        m=json.loads(b['review.json'])
        require((m['kind'],m['singles'],m['extra'],m['was'],m['now'])==('first',6,6,12,24),'breakdown')
        require(m['examples'][1]['waiting']==7 and m['examples'][1]['extra'],'all waiting')
        replay(d,b,rows)
        compare(ROOT/'examples/demo',b)
        saved=d/'result'
        export(saved,b)
        compare(saved,generate(line,tri,exes,order)[0])
        reject(lambda:export(saved,b),'overwrite')
        reject(lambda:compare(saved,generate(line,None,exes,order)[0]),'missing sheet')
        reject(lambda:compare(saved,generate(line,tri,exes,'1,2,3,4')[0]),'same waiting set, different order')
        reject(lambda:compare(saved,generate(line,tri,exes,None)[0]),'removed order')
        reject(lambda:generate(line,gold,exes,order),'other sheet')
        reject(lambda:generate('impact 3 3 3 5 6',tri,exes,order),'changed removal flags')
        for value in ['1,2,3','1,2,3,3','0,2,3,4','1,2,3,04','']:
            reject(lambda:generate(line,tri,exes,value),'invalid order')
        for desc,repl in [('renamed row',(b'Line 1',b'One')),('renamed rival',(b'Remove\tA',b'Remove\tX'))]:
            src=tri.replace(*repl)
            fresh=generate(line,src,exes,order)[0]
            for name in ('Invoice.lean','Invoice.v'):require(b[name]==fresh[name],'same formula')
            reject(lambda:compare(saved,fresh),desc)
        for field in ('response','was','singles','extra','now','examples','candidates','removed_mask','kind','rule_masks'):
            edited=dict(m);edited[field]=None
            (saved/'review.json').write_bytes((json.dumps(edited,sort_keys=True,indent=2)+'\n').encode())
            reject(lambda:compare(saved,b),field)
            (saved/'review.json').write_bytes(b['review.json'])
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for src in [tri.replace(b'\t1',b'\t3',1),tri.replace(b'Line 1',b'Line 2'),
                    tri.replace(b'\tA\tB',b'\tA\tA'),tri.replace(b'Line 3',b''),
                    tri.replace(b'Line 1',b' Name'),tri+b'\nshort',tri+b' '*262145,
                    tri+b'\nName\t1\t1\t1\t0\nName2\t1\t1\t0\t1\nName3\t0\t1\t0\t0\nName4\t1\t0\t0\t1\nName5\t0\t1\t1\t1\nName6\t1\t0\t1\t0']:
            reject(lambda:request(src),'bad input')
        for req in ['impact 2 2 0','impact 6 1 0','impact 0 1 1','impact 1 1 0 1 1 1 1 1 1 1 1',
                    'impact 5 0 32','impact 3 02 1 2 3','impact 1 1 1\n']:
            reject(lambda:generate(req,None,exes),'bad request')
        require(request(b'Rule\tRemove\n')=='impact 0 0','empty sheet')
        v,vs=generate(request(blue),blue,exes,'5,1,2,3,4,6')
        y=json.loads(v['review.json'])
        require(y['extra']==240 and y['candidates']==[3,9,12] and y['kind']=='contains','Blue')
        replay(d,v,vs)
        x,xs=generate('impact 3 3 3 5 6',None,exes,'1,4,3,2')
        require(json.loads(x['review.json'])['kind']=='additive','retain a line')
        replay(d,x,xs)
        compare(saved,b)
        print('PASS first surprise, contained surprises, additive pair and all altered records.')
