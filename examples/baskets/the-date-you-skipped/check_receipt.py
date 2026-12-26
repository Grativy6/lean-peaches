"""Round trip a record and detect menu drift, even with the same apparent outcome."""
from certify import common,generate,prepare,replay,export,compare,build,parse
from pathlib import Path
from tempfile import TemporaryDirectory
from verify import require

def reject(f,reason):
    try:f()
    except (FileExistsError,ValueError):
        print('REJECT',reason)
        return
    raise RuntimeError('missed '+reason)

def check():
    line='5 1:111 2:100 2:010 2:001'
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        exes=[build(d,i) for i in (0,3)]
        b,rows=generate(line,exes)
        require(rows[0][1]=='trap 1 2 3','expected trap')
        prepare(d)
        replay(d,b,rows)
        folder=d/'test'
        export(folder,b)
        compare(folder,generate('  '+line+'  ',exes)[0])
        print('PASS original re-read and compiled.')
        reject(lambda:export(folder,b),'already exists')
        for note,variant in [('new full witness',line+' 2:000'),
                             ('changed answer',line[:-6]),
                             ('same answer, extra unused input',line+' 1:111'),
                             ('permuted menu','5 1:111 2:100 2:001 2:010')]:
            fresh,_=generate(variant,exes)
            reject(lambda:compare(folder,fresh),note)
        for name,data in b.items():
            (folder/name).write_bytes(data+b' ')
            reject(lambda:compare(folder,b),name+' edit')
            (folder/name).write_bytes(data)
        for word in ('','2 1:11','5 0:11','5 1:01 2:2','6 1:00 7:11',
                     '５ 1:00','5 1:01 2:110','5 1:0','5 1:11 02:00'):
            reject(lambda:parse(word),'bad menu '+repr(word))
        compare(folder,b)
        print('PASS originals, changed menus, byte edits and syntax controls.')

if __name__=='__main__':check()
