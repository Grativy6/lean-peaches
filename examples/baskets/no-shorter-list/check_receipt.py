"""Exercise an aligned quote table and exact-byte replay without external data."""
from certify import ROOT,common,generate,prepare,replay,export,compare,tools,parse,cents,grid,require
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
    src=(ROOT/'example.tsv').read_bytes()
    request=grid(src)
    require(request=='4 1000 0100 0010',request)
    require(cents('9')==cents('9.0')==cents('9.00')==900,'exact cents')
    require(cents('999999999.99')==99999999999,'ceiling')
    require(grid(b'\xef\xbb\xbf'+src.replace(b'\n',b'\r\n'))==request,'different line endings')
    with TemporaryDirectory() as td:
        d=Path(td)
        exes=tools(d)
        b,rows=generate(None,src,exes)
        require(rows[0][1]=='conflict 3 7 1 1 2 3','wrong sample answer')
        prepare(d)
        replay(d,b,rows)
        folder=d/'demo'
        export(folder,b)
        compare(folder,generate(None,src,exes)[0])
        print('PASS three-line sample and proof replay.')
        reject(lambda:export(folder,b),'already exists')
        for note,variant in [('new whole match',src.replace(b'460',b'450')),
                             ('changed price, same grid',src.replace(b'460',b'470')),
                             ('same numbers, changed label',src.replace(b'Quote B',b'Quote Y')),
                             ('different line endings',src.replace(b'\n',b'\r\n'))]:
            fresh,_=generate(None,variant,exes)
            if note.startswith('new'):require(json.loads(fresh['result.json'])['result']=='match 1',note)
            else:require(fresh['Invoice.lean']==b['Invoice.lean'] and fresh['Invoice.v']==b['Invoice.v'],note)
            reject(lambda:compare(folder,fresh),note)
        raw,example=generate(request,None,exes)
        require(example==rows,'matrix answers')
        reject(lambda:compare(folder,raw),'agreement grid substituted for table')
        for name,data in b.items():
            (folder/name).write_bytes(data+b' ')
            reject(lambda:compare(folder,b),name+' edit')
            (folder/name).write_bytes(data)
        for word in ('','0.','1e4','+3','03','-7','1,245','3.005','１','1000000000',' 4','NaN'):
            reject(lambda:cents(word),'bad amount '+repr(word))
        for x in [src.replace(b'460',b''),src.replace(b'Quote C',b'Quote B'),
                  src.replace(b'Finish',b'Delivery'),src.replace(b'Invoice',b'Total'),
                  src.replace(b'450\t460',b'450'),src+b'\n',b'\xff']:
            reject(lambda:grid(x),'bad sheet')
        compare(folder,b)
        alt,other=generate(None,(ROOT/'triangle.tsv').read_bytes(),exes)
        z=json.loads(alt['result.json'])
        require(z['result']=='conflict 2 3 3 2 3' and len(z['proof_nodes'])==3,'triangle')
        replay(d,alt,other)
        print('PASS triangle, two lines necessary with three tied options.')
        print('PASS original retained and all sheet and source edits detected.')
if __name__=='__main__':check()
