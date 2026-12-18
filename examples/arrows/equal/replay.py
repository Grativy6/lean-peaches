"""Reproduce all finite exclusions with two independent matrix solvers.
Run with Python 3.11+ and g++ or clang++ supporting C++17.
"""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import columns

HERE=Path(__file__).resolve().parent
P=65537

def modular_matches(full,mod):
    exact=set()
    for line in full.read_text().splitlines():
        d,*a=map(int,line.split())
        assert 0<abs(d)<=32 and len(a)==42
        inv=pow(d,-1,P)
        rows=[]
        for j in range(7):
            v=tuple(inv*x%P for x in a[6*j:6*j+6])
            rows.append(min(v,tuple(-x%P for x in v)))
        exact.add(tuple(t for row in sorted(rows) for t in row))
    reduced={tuple(map(int,line.split())) for line in mod.read_text().splitlines()}
    assert all(len(row)==42 for row in reduced)
    assert exact==reduced and len(exact)>0
    print("Both filters produced the same",len(exact),"lists up to reversal and order.",flush=True)


def replay(w):
    cpp=os.environ.get('CXX','g++')
    def call(*args,**kw):
        subprocess.run(args,check=True,cwd=HERE,**kw)
    inp=w/'blocks'
    columns.generate(inp)
    for stem in ['columns','modular']:
        exe=w/stem
        call(cpp,'-std=c++17','-O3','-Wall','-Wextra','-Werror',
             '-fsanitize=undefined','-fno-sanitize-recover=all',stem+'.cpp','-o',exe)
        with inp.open('rb') as stream, (w/(stem+'.txt')).open('xb') as out:
            call(exe,stdin=stream,stdout=out)
    full=w/'columns.txt'
    modular_matches(full,w/'modular.txt')
    print("Matrix record",hashlib.sha256(full.read_bytes()).hexdigest(),flush=True)
    for fn,extra in [('fixed',[full]),('support',[])]:
        call(sys.executable,'-B','-u',fn+'.py',*extra)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    with TemporaryDirectory(prefix='eight-arrows-') as root:
        replay(Path(root))
