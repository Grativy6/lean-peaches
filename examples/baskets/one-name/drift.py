"""Same lookup, two literal register files. Only the one containing the new row sees a conflict."""
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess,shutil
from verify import require,ROOT,digest

with TemporaryDirectory() as td:
    folder=Path(td)
    for rel in ['rust','common/census']:
        (folder/rel).mkdir(parents=True)
    reader=folder/'rust/scope.rs'
    shutil.copyfile(ROOT/'rust/scope.rs',reader)
    base=(ROOT/'common/census/appearances.tsv').read_bytes()
    src=folder/'common/census/appearances.tsv'
    exe=folder/'scope'
    query='read 1110020 DeskLaw 0\naudit 1110020\n'
    no_change='Quota.DeskLaw\nambiguous-names 0\n'
    print('Identical source code',digest(reader),'identical query',query.strip().replace('\n',' / '))
    for title,extra,want in [
            ('seven modules',b'',no_change),
            ('duplicate copy',b'extra\tQuota\tDeskLaw\n',no_change),
            ('new owner row',b'extra\tLamp\tDeskLaw\n','ambiguous\nambiguous-names 1\n')]:
        src.write_bytes(base+extra)
        subprocess.run(['rustc','-Dwarnings','--edition=2021',str(reader),'-o',str(exe)],check=True,timeout=30)
        p=subprocess.run([exe],input=query,text=True,capture_output=True,timeout=5,check=True)
        require(not p.stderr and p.stdout==want,'unexpected result')
        print(title,digest(src),p.stdout.strip().replace('\n',' / '))
    print('PASS a duplicate copy preserves the answer. A distinct owner using this name and mark reopens it.')
