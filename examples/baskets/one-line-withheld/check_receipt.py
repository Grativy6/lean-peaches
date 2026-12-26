"""Replay two local public statements. The input never contains a private amount."""
from certify import ROOT,common,generate,prepare,replay,export,compare,programs,grid,public_request,require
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
    require(grid(raw)=='3 100 010 001 000','public comparison rows')
    require(grid(b'Line\tInvoice\tA\tB\n')=='0 - -','no public prices')
    with TemporaryDirectory() as td:
        d=Path(td)
        exes=programs(d)
        prepare(d)
        b,rows=generate(None,raw,exes)
        meta=json.loads(b['range.json'])
        require(meta['possible_conflict_sizes']==[1,2,3,4] and meta['whole_match_possible'],'open')
        require(meta['visible_review']=={'matching_quotes':[4]},'public match')
        replay(d,b,rows)
        folder=d/'demo'
        export(folder,b)
        compare(folder,generate(None,raw,exes)[0])
        print('PASS complete comparison using visible table only.')
        a,y=generate('3 100 010 001',None,exes)
        small=json.loads(a['range.json'])
        require(small['possible_conflict_sizes']==[1,2,3] and not small['whole_match_possible'],'closed')
        require(small['visible_review']['visible_indices']==[1,2,3],'observed positions')
        replay(d,a,y)
        print('PASS visible conflict even for the easiest hidden completion.')
        reject(lambda:compare(folder,a),'different scope')
        reject(lambda:export(folder,a),'existing destination')
        for note,version in [('same flags, new price',raw.replace(b'460',b'470')),
                             ('different flag',raw.replace(b'460',b'450')),
                             ('different visible label',raw.replace(b'Cut plate',b'Cut stock')),
                             ('changed formatting',raw.replace(b'\n',b'\r\n'))]:
            other,_=generate(None,version,exes)
            reject(lambda:compare(folder,other),note)
        reject(lambda:compare(folder,generate('3 100 010 001 000',None,exes)[0]),'grid in place of sheet')
        for name,data in b.items():
            (folder/name).write_bytes(data+b' ')
            reject(lambda:compare(folder,b),name+' edit')
            (folder/name).write_bytes(data)
        for bad in [raw.replace(b'450',b''),raw.replace(b'460',b'?'),raw.replace(b'Quote D',b'Quote C'),
                    raw.replace(b'Finish',b'Cut plate'),raw.replace(b'Invoice',b'Total'),b'\xff']:
            reject(lambda:grid(bad),'ambiguous visible input')
        for bad in ['0','0 0','17 '+'1'*17,'4 011-','1 ?','1 09']:
            reject(lambda:public_request(bad),'undisclosed or invalid flag')
        compare(folder,b)
        print('PASS no private source input, original retained, edits and invalid requests rejected.')
if __name__=='__main__':check()
