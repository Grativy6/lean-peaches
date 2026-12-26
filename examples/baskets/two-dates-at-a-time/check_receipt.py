"""Round trips and inputs that must not survive a receipt handoff."""
from certify import common,generate,build,compare,export,prepare,replay,schedule
from pathlib import Path
from tempfile import TemporaryDirectory
from verify import require
import json

def reject(f,title):
    try:f()
    except (ValueError,FileExistsError):
        print('REJECT',title)
        return
    raise ValueError('Missed '+title)

def run_tests():
    common()
    with TemporaryDirectory() as td:
        d=Path(td)
        bins=[build(d,b) for b in (0,3)]
        prepare(d)
        line='5 1-2 2-3 2-4 4-5'
        linked=generate(line,bins)
        split=generate('5 1-2 2-3 2-4 4-3',bins)
        require(json.loads(linked['schedule.json'])['result']=='linked','linked result')
        require(json.loads(split['schedule.json'])['result']=='split','split result')
        for name,files in [('linked',linked),('split',split)]:
            replay(d,files)
            out=d/name
            export(out,files)
            compare(out,files)
            print('PASS',name,'save and reread')
        path=d/'linked'
        compare(path,generate('  5   1-2 2-3   2-4 4-5 ',bins))
        reject(lambda:compare(path,split),'changed comparison, different answer')
        reject(lambda:compare(path,generate('5 1-2 2-3 2-4 3-5',bins)),'changed comparison, same answer')
        reject(lambda:compare(path,generate('5 2-3 1-2 2-4 4-5',bins)),'changed test order')
        reject(lambda:export(path,split),'existing destination')
        for name,data in linked.items():
            (path/name).write_bytes(data+b' ')
            reject(lambda:compare(path,linked),'altered '+name)
            (path/name).write_bytes(data)
        compare(path,linked)
        for q in ('','02 1-2','2 1-0','3 1-4','3 2-２','4 1-2|3','1','65'):
            reject(lambda:schedule(q),'invalid schedule '+repr(q))
        print('PASS source, policy comparison, three independent byte edits and input checks.')
if __name__=='__main__':run_tests()
