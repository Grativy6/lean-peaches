"""Challenge the accounting on an overlapping sheet and two boundary examples."""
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
    blue,gold=[(ROOT/(k+'.tsv')).read_bytes() for k in ('blue','gold')]
    line=request(blue,'1')
    require(line=='audit 5 19 12 22 24' and request(gold,'1')=='audit 5 14 17 22 24','masks')
    with TemporaryDirectory() as temp:
        d=Path(temp);exes=programs(d);prepare(d)
        b,rows=generate(line,blue,exes,'29','1')
        m=json.loads(b['review.json'])
        require([m[x] for x in ('total','distinct','repeat','nonminimal')]==[36,4,3,29],'partition')
        require(m['pairs']==[[0,12],[29,27]],'witnesses')
        require(m['paths'][2]['path']==[5,3,5,5] and m['paths'][3]['path']==[5,3,3,5],'choices')
        replay(d,b,rows)
        saved=d/'result'
        export(saved,b)
        compare(saved,generate(line,blue,exes,'29','1')[0])
        reject(lambda:export(saved,b),'overwrite')
        reject(lambda:compare(saved,generate(line,None,exes,'29')[0]),'missing sheet')
        reject(lambda:compare(saved,generate(line,blue,exes,'27','1')[0]),'same group different ID')
        reject(lambda:compare(saved,generate(line,blue,exes,None,'1')[0]),'removed ID')
        reject(lambda:generate(line,gold,exes,'29','1'),'other sheet')
        for value in ['36','-1','02','0.2','']:
            reject(lambda:generate(line,blue,exes,value,'1'),'invalid ID')
        for desc,repl in [('renamed row',(b'Finish',b'Color')),('same flags',(b'300',b'310'))]:
            src=blue.replace(*repl)
            fresh=generate(line,src,exes,'29','1')[0]
            for name in ('Invoice.lean','Invoice.v'):require(b[name]==fresh[name],'proof equivariance')
            reject(lambda:compare(saved,fresh),desc)
        for field in ('response','distinct','total','repeat','nonminimal','groups','paths','pairs','decision','row_masks'):
            edited=dict(m);edited[field]=None
            (saved/'review.json').write_bytes((json.dumps(edited,sort_keys=True,indent=2)+'\n').encode())
            reject(lambda:compare(saved,b),field)
            (saved/'review.json').write_bytes(b['review.json'])
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for src in [blue.replace(b'450\t450',b'450\t449',1),blue.replace(b'135',b'13.151'),
                    blue.replace(b'\tA\tB',b'\tA\tA'),blue.replace(b'Finish',b'Plate'),blue+b'bad row',blue+b' '*262145]:
            reject(lambda:request(src,'1'),'bad input')
        for cap in ['18','01',None]:
            reject(lambda:request(blue,cap),'bad cap')
        for req in ['audit 2 4','audit 6 1','audit 0 1','audit 1 0 1 1 1 1 1 1']:
            reject(lambda:generate(req,None,exes),'bad request')
        zero=b'Line\tInvoice\tWhole\tRival\n'
        require(request(zero,'0')=='audit 1 1','zero items is one empty test')
        v,vs=generate('audit 2 1 1',None,exes,'0')
        require(json.loads(v['review.json'])['decision']=='exact product','shared singleton')
        replay(d,v,vs)
        x,xs=generate('audit 3 3 0 6',None,exes)
        require(json.loads(x['review.json'])['total']==0,'empty block')
        replay(d,x,xs)
        compare(saved,b)
        print('PASS overlap, repeated singleton, empty block and all altered records.')
