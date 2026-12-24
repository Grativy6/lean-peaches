"""Replay the measured local value graph with the lab's own pinned build.
Use Python 3.11+ and Lean 4.37.0-rc1 with the warning lab's Mathlib in LEAN_PATH.
No downloads. Normal usage checks the tables and writes only in a temporary folder.
"""
from pathlib import Path
import collections
import concurrent.futures
import json
import os
from graphlib import TopologicalSorter
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DECK = HERE.parent
LAB = DECK.parent / 'examples/warning-lab'
sys.path.insert(0, str(LAB))
import check_all

def require(ok, why):
    if not ok:
        raise ValueError(why)

def packed(d):
    return (json.dumps(d, ensure_ascii=False, sort_keys=True, separators=(',', ':'))+'\n').encode()

def extract(tmp, model, jobs=2, partial=False):
    """Compile one query per target batch. Module identity includes its path and pinned imports."""
    deps, dest, ordered, records, want, version = model
    root = tmp/'compiled'
    counts = collections.Counter(mod for mod, h in deps)
    base = [str(Path(v).resolve()) for v in os.environ['LEAN_PATH'].split(os.pathsep) if v]
    template = (HERE/'Inspect.lean.in').read_text(encoding='utf8')
    def inspect(task):
        idx, (rec,(batch,targets)) = task
        versions = {}
        for key in batch.items():
            for mod,h in ordered[key].items():
                require(versions.setdefault(mod,h)==h, (rec,mod))
        def folder(m):
            return root/versions[m] if counts[m]>1 else root/'common'
        if partial and not all((folder(m)/(m+'.olean')).is_file() for m in versions):
            return None
        tree = tmp / ('batch-'+str(idx))
        tree.mkdir(exist_ok=True)
        roots = set(batch)
        for key in batch.items():
            roots.difference_update(m for m,_ in deps[key])
        imports = '\n'.join('import '+m for m in sorted(roots))
        code = (template.replace('--%imports%',imports)
                .replace('--%modules%',json.dumps(sorted(versions),ensure_ascii=False))
                .replace('--%targets%',json.dumps(sorted(targets),ensure_ascii=False)))
        paths = [str(folder(m)) for m in sorted(versions) if counts[m]>1]
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(paths+[str(root/'common')]+base),
                   LEAN_NUM_THREADS='1')
        (tree/'Inspect.lean').write_text(code,encoding='utf8')
        result = subprocess.run(['lean','-j1','-s65536','Inspect.lean'], cwd=tree,env=env,
                                text=True,encoding='utf8',capture_output=True,timeout=480)
        require(not result.returncode,(rec,result.stderr[-300:],'\n'.join(line for line in result.stdout.splitlines() if not line.startswith('@peach '))[-640:]))
        def module(m):
            return dest[m,versions[m]][0].as_posix()
        blocks = {}
        seeds = {}
        for line in result.stdout.splitlines():
            if not line.startswith('@peach '):continue
            m,n,kind,refs = json.loads(line[7:])
            k = module(m),n
            require(k not in blocks,('duplicate',k))
            blocks[k] = kind,tuple(sorted((module(mm),nn) for mm,nn in refs))
            if n in targets:
                require(n not in seeds,('multiple candidates',n))
                seeds[n]=k
        require(set(seeds)==set(targets),('unread targets',rec))
        print(rec.as_posix(),len(seeds),len(blocks),flush=True)
        return rec.as_posix(),seeds,blocks

    rows={}; codes={}; distinct=set()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        for report in pool.map(inspect,enumerate(sorted(records.items()))):
            if not report:continue
            rec,seeds,blocks = report
            # The same generated equation lemma can reside in different
            # modules depending on import order. Intern a node only when
            # its entire resolved local reference graph agrees. No joining
            # two different import environments through a shared spelling.
            key_order={k:blocks[k][1] for k in sorted(blocks)}
            index={}
            for k in TopologicalSorter(key_order).static_order():
                kind,refs=blocks[k]
                node=(*k,kind,tuple(index[c] for c in refs))
                index[k]=codes.setdefault(node,len(codes))
            rows[rec]=[index[k]for k in sorted(seeds.values())]
            distinct.update(seeds)
    if partial:return len(rows)
    require(len(rows)==len(records) and distinct==set(want),'scope mismatch')
    files=sorted({v[0] for v in codes})
    byfile={v:i for i,v in enumerate(files)}
    return {'format':'scoped-local-values/1','files':files,
            'nodes':[[byfile[f],n,kind,refs]for f,n,kind,refs in codes],
            'seeds':rows}

def main():
    with tempfile.TemporaryDirectory(prefix='peachedex-review-') as temp:
        tmp = Path(temp)
        build = tmp/'compiled'
        build.mkdir()
        model = check_all.plan(LAB)
        check_all.compile_all(LAB, 4, build, model)
        evidence = extract(tmp,model)
        require(packed(evidence)==(DECK/'data/bodies.json').read_bytes(),'graph changed')
        print('PASS every extracted name, batch, and local body reference')

if __name__=='__main__':main()
