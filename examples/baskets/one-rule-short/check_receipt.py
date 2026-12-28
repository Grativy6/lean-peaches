"""Challenge exact edits, unchanged orders, labels, source bytes and boundary inputs."""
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
    rule='3,5'
    order='5,1,2,3,4,6'
    line=request(blue,'1',rule)
    require(line=='price 5 20 0 19 12 22 24' and request(gold,'1',rule,'5')=='price 5 20 5 14 17 22 24','masks')
    with TemporaryDirectory() as temp:
        d=Path(temp);exes=programs(d);prepare(d)
        b,rows=generate(line,blue,exes,order,'1')
        m=json.loads(b['review.json'])
        require((m['effect'],m['price'],m['floor'],m['extra'])==('admit',60,12,1),'price and extension')
        require(m['examples'][2]['waiting']==23 and m['examples'][2]['after'],'ABCE waiting')
        replay(d,b,rows)
        compare(ROOT/'examples/demo',b)
        saved=d/'result'
        export(saved,b)
        compare(saved,generate(line,blue,exes,order,'1')[0])
        reject(lambda:export(saved,b),'overwrite')
        reject(lambda:compare(saved,generate(line,None,exes,order)[0]),'missing sheet')
        reject(lambda:compare(saved,generate(line,blue,exes,'5,1,3,2,4,6','1')[0]),'same waiting set, different order')
        reject(lambda:compare(saved,generate(line,blue,exes,None,'1')[0]),'removed order')
        reject(lambda:generate(line,gold,exes,order,'1'),'other sheet')
        reject(lambda:compare(saved,generate(request(blue,'1',rule,'3'),blue,exes,order,'1')[0]),'same price, reverse direction')
        for value in ['1,2,3,4,5','1,2,3,3,5,6','0,2,3,4,5,6','1,2,3,4,5,07','']:
            reject(lambda:generate(line,blue,exes,value,'1'),'invalid order')
        for ids,drop in [('1,1',None),('3,2','2'),('1,2','0'),('3,5','2'),('3,5','03'),('0',None),('6',None)]:
            reject(lambda:request(blue,'1',ids,drop),'bad IDs')
        for desc,repl in [('renamed row',(b'Finish',b'Color')),('same flags',(b'300',b'310'))]:
            src=blue.replace(*repl)
            fresh=generate(line,src,exes,order,'1')[0]
            for name in ('Invoice.lean','Invoice.v'):require(b[name]==fresh[name],'proof equivariance')
            reject(lambda:compare(saved,fresh),desc)
        for field in ('response','price','floor','base','extra','examples','removed_rival','rule_mask','decision','row_masks'):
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
            reject(lambda:request(src,'1',rule),'bad input')
        for cap in ['18','01',None]:
            reject(lambda:request(blue,cap,rule),'bad cap')
        for req in ['price 2 4 0','price 6 1 0','price 0 1 0','price 1 1 0 1 1 1 1 1 1 1',
                    'price 5 21 0 19 12 22 24','price 5 20 1 19 12 22 24','price 1 1 0 0']:
            reject(lambda:generate(req,None,exes),'bad or inapplicable request')
        zero=b'Line\tInvoice\tWhole\tRival\n'
        require(request(zero,'0','1')=='price 1 1 0 1','zero items is one empty test')
        v,vs=generate(request(blue,'1',rule,'5'),blue,exes,'1,2,3,4,5,6','1')
        y=json.loads(v['review.json'])
        require(y['price']==72 and y['effect']=='refuse' and not y['examples'][-1]['after']
                and not y['examples'][-1]['before'],'reverse case and unaffected order')
        replay(d,v,vs)
        x,xs=generate('price 0 0 0',None,exes,'1')
        require(json.loads(x['review.json'])['price']==1,'empty family')
        replay(d,x,xs)
        compare(saved,b)
        print('PASS both edit directions, empty family, unchanged verdict and all altered records.')
