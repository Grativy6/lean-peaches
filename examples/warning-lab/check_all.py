"""Verify the recorded proof inputs. Optionally rebuild each distinct module once.
Use Python 3.11+ with the pinned Lean and Mathlib. No downloads or repository writes.
"""
from pathlib import Path
import argparse,collections,concurrent.futures,hashlib,os,re,shutil,subprocess,sys,tempfile,time,json
HERE=Path(__file__).resolve().parent
def require(x,why):
    if not x:raise ValueError(why)
def digest(b):return hashlib.sha256(b).hexdigest()
def files_under(folder,suffix):
    for here,dirs,names in os.walk(folder):
        dirs[:]=[x for x in dirs if not x.startswith('.') and x!='__pycache__']
        for name in names:
            if name.endswith(suffix):yield Path(here)/name

def edition_sources(home):
    """Verify the two normalized files and the original proof-export digests."""
    stamps=home/'receipt-archives'/'2026-12-22-room-a-stripes'
    record=json.loads((stamps/'edition.json').read_bytes())
    edits=record['source_edits']
    require(set(edits)=={'Distant.lean','MiddleSpacing.lean'}, 'Unknown source adjustments')
    for name,info in edits.items():
        raw=(home/'work'/'room-a-stripes'/name).read_bytes()
        require(digest(raw)==info['after'],name)
        lines=raw.splitlines(True)
        index=info['line']-1
        lines[index]=lines[index].removesuffix(b'\n')+b' '*info['spaces']+b'\n'
        require(digest(b''.join(lines))==info['before'],'Original bytes differ for '+name)
    affected={}
    for p in stamps.glob('*Audit.json'):
        d=json.loads(p.read_bytes())
        for name in edits.keys()&d['sources'].keys():
            require(d['sources'][name]==edits[name]['after'],(p,name))
            affected[p.stem]=d['export']
    later=json.loads((stamps/'additional-exports.json').read_bytes())
    first=record['identical_exports']
    require(len(first)==28 and len(later)==37 and not (first.keys() & later.keys()), 'Edition overlap')
    require(affected==first|later,'Export manifest mismatch')
    # LaneAudit uses two one-reader records joined by the same export. Count only the combined report.
    lane=json.loads((stamps/'LaneAudit.json').read_bytes())
    first,second=(json.loads((stamps/n).read_bytes()) for n in ('lane-first.json','lane-second.json'))
    require(lane['evidence']=={k:digest((stamps/k).read_bytes()) for k in ('lane-first.json','lane-second.json')},'Lane receipt hashes')
    require(all(first[k]==lane[k] for k in ('sources','targets','axioms','export','export_bytes','lean')), 'Different first input')
    require(second['proof']==first['export'] and second['size']==first['export_bytes'] and second['exit']==0,'Different second input')
    require(second['targets']==first['targets'] and set(second['found'])==set(first['targets']),'Different second inventory')
    require(lane['readers']==first['readers']+[second['result']],'Lane reader mismatch')
    for name,h in lane['runners'].items():
        require(digest((home/'work'/'room-a-stripes'/name).read_bytes())==h, name)
    print('PASS two source adjustments and 65 recorded export hashes.',flush=True)

def plan(home):
    edition_sources(home)
    table=collections.defaultdict(dict)
    for f in sorted(files_under(home/'work',".lean")):
        raw=f.read_bytes()
        require(f.stem.isidentifier(),f)
        table[f.stem][digest(raw)]=(f.relative_to(home),raw)
    records={}
    allmods=set()
    versions=set()
    want=collections.defaultdict(set)
    for rec in sorted(files_under(home,".json")):
        if rec==home/'receipt-archives'/'2026-12-22-room-a-stripes'/'lane-first.json':continue
        if rec.stat().st_size>10000000:continue
        d=json.loads(rec.read_bytes())
        if not isinstance(d,dict) or "sources" not in d or "axioms" not in d:continue
        sources={Path(k).stem:h for k,h in d["sources"].items()}
        require(sources and len(sources)==len(d['sources']),rec)
        for n,h in sources.items():require(h in table[n],(rec,n,h))
        require(set(d.get("targets",d["axioms"]))==set(d["axioms"]),rec)
        require(len(d["readers"])==2 and 'accepts' in d["readers"][0] and 'checked ' in d["readers"][1],rec)
        require(re.fullmatch('[0-9a-f]{64}',d['export']),rec)
        versions.add(d['lean'])
        for n,x in d['axioms'].items():
            require(set(x)<={'propext','Classical.choice','Quot.sound'},(rec,n,x))
            want[n].add(tuple(sorted(x)))
        records[rec.relative_to(home)]=(sources,d['axioms'])
        allmods.update(sources.items())
    require(len(records)==167 and len(allmods)==1939 and len(want)==10904, 'Unexpected edition inventory')
    require(len(versions)==1,versions)
    deps={};dest={}
    for ident in allmods:
        name,h=ident
        p,src=table[name][h]
        refs=[]
        for lib in re.findall(r'(?m)^(?:public )?import +([\w.]+)',src.decode('utf-8')):
            if lib.split('.')[0] in ('Mathlib','Lean','Std','Init','Batteries'):continue
            values={m[lib] for m,_ in records.values() if m.get(name)==h and lib in m}
            if not values and len(table[lib])==1:values=set(table[lib])
            require(len(values)==1,('ambiguous import',p,lib,values))
            item=lib,values.pop()
            require(item in allmods,('missing import',p,lib))
            refs.append(item)
        deps[ident]=set(refs);dest[ident]=(p,src)
    ordered={}
    def build(node):
        if node in ordered:return ordered[node]
        scope={node[0]:node[1]}
        for parent in deps[node]:
            for k,v in build(parent).items():
                require(k not in scope or scope[k]==v,('conflicting versions',node,k))
                scope[k]=v
        ordered[node]=scope
        return scope
    for n in sorted(deps):build(n)
    for record,(declared,_) in records.items():
        for key in declared.items():
            for parent,h in deps[key]:
                if parent in declared:require(declared[parent]==h,(record,parent))
    print('PASS',len(records),'proof records,',len(deps),'distinct source modules,',len(want),'distinct target names',flush=True)
    print('Pinned toolchain',next(iter(versions)),flush=True)
    return deps,dest,ordered,records,want,next(iter(versions))

def compile_all(home,jobs,tmp,model):
    deps,dest,ordered,records,want,version=model
    root=Path(tmp)
    require('version 4.37.0-rc1,' in subprocess.check_output(['lean','--version'],cwd=home,text=True),'Lean version')
    basepath=[str(Path(v).resolve()) for v in os.environ.get('LEAN_PATH','').split(os.pathsep) if v]
    require(basepath,'Use lake env python3 check_all.py --compile')
    shared=root/'common'
    shared.mkdir(exist_ok=True)
    counts=collections.Counter(k for k,h in deps)
    def outdir(key):return root/key[1] if counts[key[0]]>1 else shared
    def build(key):
        name,h=key
        p,raw=dest[key]
        d=outdir(key)
        d.mkdir(exist_ok=True)
        file=d/(name+'.lean')
        file.write_bytes(raw)
        require(digest(file.read_bytes())==h,str(p))
        paths=[str(outdir(item)) for item in ordered[key].items() if counts[item[0]]>1]
        env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join([*paths,str(shared),*basepath]))
        flags=['-DautoImplicit=false'] if p.parts[1]=='room-a-stripes' else []
        tm=time.monotonic()
        args=['lean','-j1','-s65536','-DwarningAsError=true',*flags,'-o',name+'.olean',name+'.lean']
        result=subprocess.run(args,cwd=d,env=env,timeout=900,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        require(not result.returncode and 'sorryAx' not in result.stdout,(str(p),result.returncode,result.stdout[:1200]))
        print('Compiled',str(p),round(time.monotonic()-tm,2),flush=True)
        ax={}
        for line in result.stdout.splitlines():
            m=re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
            if m:ax[m[1]]=tuple(sorted(m[2].split(', '))) if m[2] else ()
        return ax
    weight=collections.Counter(item for scope in ordered.values() for item in scope.items())
    pending=set(ordered)
    done={};failed=set();waiting={}
    lookup=collections.defaultdict(set)
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        while pending or waiting:
            ready=sorted([key for key in pending if deps[key]<=done.keys()],key=lambda x:(-weight[x],x))
            for key in ready[:jobs-len(waiting)]:
                pending.remove(key)
                waiting[ex.submit(build,key)]=key
            if not waiting:break
            finished,_=concurrent.futures.wait(waiting,return_when=concurrent.futures.FIRST_COMPLETED)
            for job in finished:
                node=waiting.pop(job)
                try:
                    result=job.result()
                    done[node]=result
                    for n,x in result.items():lookup[n].add(x)
                except Exception as e:
                    print('FAILED',node[0],str(e)[:1300],flush=True);failed.add(node)
    print('Finished',len(done),'failed',len(failed),'skipped',len(pending),flush=True)
    require(not pending and not failed,'Build incomplete')
    unseen=[(n,x) for n,v in want.items() for x in v if x not in lookup[n]]
    require(not unseen,('Missing or changed axiom reports',len(unseen),unseen[:5]))
    mismatches=[]
    for f,(byname,expected) in records.items():
        actual={}
        for key in byname.items():actual.update(done[key])
        for target,x in expected.items():
            if actual.get(target)!=tuple(sorted(x)):mismatches.append((str(f),target))
    require(not mismatches,('Per-record mismatch',len(mismatches),mismatches[:8]))
    print('PASS every individual name and axiom entry in',len(records),'records.')
    print('PASS compiled and matched',sum(len(v) for v in want.values()),'distinct name/axiom pairs.',flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compile',action='store_true')
    parser.add_argument('--jobs',type=int,choices=range(1,9),default=2)
    args=parser.parse_args()
    model=plan(HERE)
    if args.compile:
        with tempfile.TemporaryDirectory(prefix='warning-lab-') as root:
            compile_all(HERE,args.jobs,root,model)
if __name__=='__main__':main()
