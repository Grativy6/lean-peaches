"""Replay two local public statements. The input never contains a private amount."""
from certify import ROOT,common,generate,prepare,replay,export,compare,programs,grid,public_request,evaluate,require
from pathlib import Path
from tempfile import TemporaryDirectory
import json

def reject(f,reason):
    try:f()
    except (ValueError,FileExistsError):
        print('REJECT',reason)
        return
    raise RuntimeError('missed '+reason)

def check():
    common()
    raw=(ROOT/'visible.tsv').read_bytes()
    require(grid(raw)=='3 100 000 010 000 000 000','public comparison rows')
    require(grid(b'Line\tInvoice\tA\tB\n')=='0 - -','no public prices')
    with TemporaryDirectory() as td:
        d=Path(td)
        exes=programs(d)
        prepare(d)
        b,rows=generate(None,raw,exes)
        meta=json.loads(b['profile.json'])
        require([evaluate(meta,h) for h in (1,2,3,4,5,1000000)]==[(True,2+j) for j in (1,2,3,4,4,4)],'open')
        require(meta['visibly_matching']==[2,4,5,6] and meta['visibly_eliminated']==[1,3],'public match')
        replay(d,b,rows)
        folder=d/'demo'
        export(folder,b)
        compare(folder,generate(None,raw,exes)[0])
        print('PASS complete comparison using visible table only.')
        a,y=generate('3 100 010 001',None,exes)
        small=json.loads(a['profile.json'])
        require([evaluate(small,h) for h in (1,10,1000)]==[(False,3)]*3,'closed')
        require(small['supporting_visible_lines']==[1,2,3],'observed positions')
        replay(d,a,y)
        print('PASS visible conflict even for the easiest hidden completion.')
        reject(lambda:compare(folder,a),'different scope')
        reject(lambda:export(folder,a),'existing destination')
        for note,version in [('same flags, new price',raw.replace(b'470',b'490')),
                             ('different flag',raw.replace(b'470',b'450')),
                             ('different visible label',raw.replace(b'Plate',b'Cut stock')),
                             ('changed formatting',raw.replace(b'\n',b'\r\n'))]:
            other,_=generate(None,version,exes)
            reject(lambda:compare(folder,other),note)
        reject(lambda:compare(folder,generate('3 100 000 010 000 000 000',None,exes)[0]),'grid in place of sheet')
        for name,data in b.items():
            (folder/name).write_bytes(data+b' ')
            reject(lambda:compare(folder,b),name+' edit')
            (folder/name).write_bytes(data)
        for bad in [raw.replace(b'450',b''),raw.replace(b'470',b'?'),raw.replace(b'Quote D',b'Quote C'),
                    raw.replace(b'Finish',b'Plate'),raw.replace(b'Invoice',b'Total'),b'\xff']:
            reject(lambda:grid(bad),'ambiguous visible input')
        for bad in ['0','0 0','18 '+'1'*18,'4 011-','1 ?','1 09']:
            reject(lambda:public_request(bad),'undisclosed or invalid flag')
        reject(lambda:evaluate(meta,0),'zero hidden requested on a positive-only report')
        compare(folder,b)
        print('PASS no private source input, original retained, edits and invalid requests rejected.')
if __name__=='__main__':check()
