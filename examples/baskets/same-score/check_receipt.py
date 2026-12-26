"""Replay a policy edit, a safe change and a supplied order. Challenge both price files."""
from tempfile import TemporaryDirectory
from pathlib import Path
import json
from certify import ROOT,common,request,generate,compare,export,prepare,replay_pair,programs,require

def reject(f,title):
    try:f()
    except (ValueError,FileExistsError):
        print('REJECT',title)
        return
    raise ValueError('unexpected success '+title)

if __name__=='__main__':
    common()
    blue,gold=[(ROOT/(k+'.tsv')).read_bytes() for k in ('blue','gold')]
    raw=[blue,gold];line=request(raw,['1','1'])
    require(line=='compare 4 1 4 1 5 0111 0101 1001 1010 0100 1011 0101 0101 0110 1000','map')
    with TemporaryDirectory() as temp:
        d=Path(temp);exes=programs(d);prepare(d)
        seq='4,5,1,2,3,6'
        b,rows=generate(line,raw,exes,seq)
        m=json.loads(b['review.json'])
        require(m['blue_passes']==m['gold_passes']==348 and m['changes']==48 and m['totals']==[348,24,24,324],'totals')
        require(m['supplied_order']['blue'] and not m['supplied_order']['gold'],'Blue only')
        require(m['blue_to_gold']['order']==[4,5,1,2,3,6] and m['gold_to_blue']['order']==[2,6,1,3,4,5],'witnesses')
        replay_pair(d,b,rows)
        saved=d/'result'
        export(saved,b)
        compare(saved,generate(line,raw,exes,seq)[0])
        reject(lambda:export(saved,b),'overwrite')
        reject(lambda:compare(saved,generate(line,None,exes,seq)[0]),'comparison without sheets')
        reject(lambda:compare(saved,generate(line,raw,exes,None)[0]),'without order')
        other,rr=generate(line,raw,exes,'2,6,1,3,4,5')
        test=json.loads(other['review.json'])['supplied_order']
        require(not test['blue'] and test['gold'],'Gold only')
        reject(lambda:compare(saved,other),'reverse example')
        for order in ['','1,2,2,4,5,6','1,2,3,4,5','0,1,2,3,4,5','1,2,3,4,5,7','01,2,3,4,5,6']:
            reject(lambda:generate(line,raw,exes,order),'malformed order')
        for pos in (0,1):
            for desc,repl in [('renamed row',(b'Finish',b'Color')),('mismatch amount',(b'300',b'310'))]:
                src=raw.copy();src[pos]=src[pos].replace(*repl)
                fresh=generate(line,src,exes,seq)[0]
                for name in ('Invoice.lean','Invoice.v'):require(b[name]==fresh[name],'same flags')
                reject(lambda:compare(saved,fresh),desc+' in file '+str(pos+1))
        for title,field in [('total','changes'),('first verdict','blue_to_gold'),('vice versa','gold_to_blue'),
                            ('position','positions'),('altered row','blue_rules'),('order','supplied_order')]:
            edited=dict(m);edited[field]=None
            (saved/'review.json').write_bytes((json.dumps(edited,sort_keys=True,indent=2)+'\n').encode())
            reject(lambda:compare(saved,b),title)
            (saved/'review.json').write_bytes(b['review.json'])
        for name,data in b.items():
            (saved/name).write_bytes(data+b' ')
            reject(lambda:compare(saved,b),name+' edited')
            (saved/name).write_bytes(data)
        for src in [blue.replace(b'450\t450',b'450\t449',1),blue.replace(b'135',b'13.151'),
                    blue.replace(b'\tA\tB',b'\tB\tA'),blue.replace(b'\tA\tB',b'\tA\tA'),
                    blue.replace(b'Finish',b'Plate'),blue+b'bad row',blue+b' '*262145]:
            reject(lambda:request([src,gold],['1','1']),'malformed or mismatched inputs')
        for caps in [None,['1'],['18','0'],['1','02']]:
            reject(lambda:request(raw,caps),'caps')
        reject(lambda:generate(line,[gold,blue],exes,seq),'changed comparison flags')
        fresh,r=generate('compare 2 1 2 1 2 01 10 10 01',None,exes)
        require(json.loads(fresh['review.json'])['changes']==0,'equivalent edit')
        replay_pair(d,fresh,r)
        compare(saved,b)
        print('PASS two directions, direct order, safe remapping and edited inputs.')
