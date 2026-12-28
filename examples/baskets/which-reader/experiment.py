"""Linux experiment. Build the clean-peaches-reader from three pinned local Git trees.
Supply the path of an existing clone. No checkout or network operation is needed.
The JSON is an observation from this host, not a signed attestation.
"""
import base64, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path

REVS = ['403091992c3f47a6b900ce40b351d780f501244e',
        '9369883864e62ae81e05813b779bf31b18eec9b0',
        'eefab29be2251acede1e3f8a043d7a392daf2d2a']
INPUTS = ['examples/requests/signed-row.json','examples/receipts/states/forced.json']
NAME='clean-peaches-reader'
CASES = [('edit', ['--json','--change','-','coordinate','2','11'],0,0),
         ('info', ['--receipt-info','-'],1,0),
         ('control', ['--json','--change','-','unknown-field'],0,2)]

def require(b, reason):
    if not b: raise ValueError(reason)

def sha(x): return hashlib.sha256(x).hexdigest()
def digest(x): return 'sha256:'+sha(x)
def b64(x):return base64.b64encode(x).decode('ascii')
def cmd(argv,**kw):
    p=subprocess.run(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=200,**kw)
    require(p.returncode==0,(argv[0],p.stderr[-820:]))
    return p

def read_sources(repo,c):
    def git(*args):
        return cmd(['git','--no-replace-objects','-C',str(repo),*args]).stdout
    require(git('rev-parse',c+'^{commit}').decode().strip()==c,'revision')
    paths=git('ls-tree','-r','--name-only',c,'--','reader').decode().splitlines()
    paths=[s for s in paths if s.startswith(('reader/src/','reader/keystones/')) or
           s in ('reader/Cargo.toml','reader/Cargo.lock')]
    def read(path):return git('cat-file','blob',c+':'+path)
    blobs={s:read(s) for s in paths}
    for k,src in list(blobs.items()):
        if k.endswith('.rs'):
            for b in re.findall(rb'include_(?:bytes|str)!\("([^"]+)"\)',src):
                p=os.path.normpath(str(Path(k).parent/b.decode()))
                require(p.startswith(('reader/keystones/','checkpoints/')),p)
                if p not in blobs:blobs[p]=read(p)
    require(b'version = "0.1.0"' in blobs['reader/Cargo.toml'],'crate version')
    return blobs,[read(x) for x in INPUTS]

def watch(exe, args, data, status, expected):
    # The original readers block until EOF on stdin. Read the kernel's link
    # for this very child before sending it any part of the ticket.
    with subprocess.Popen([str(exe),*args],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE,cwd=exe.parent) as p:
        try:
            require(p.poll() is None,'premature exit')
            active=Path('/proc')/str(p.pid)/'exe'
            with active.open('rb') as handle:
                observed=handle.read()
                require(os.path.samestat(os.fstat(handle.fileno()),exe.stat()),'different file')
            require(p.poll() is None and observed==expected,'different image')
            out,err=p.communicate(data,timeout=12)
            require(p.returncode==status,(p.returncode,out[:80],err[:300]))
            require((out and not err) if status==0 else (err and not out),'stream')
        finally:
            if p.poll() is None:
                p.kill()
                p.wait()
    return {'main_sha256':sha(observed),'request_sha256':sha(data),
            'stdout_b64':b64(out),'stderr_b64':b64(err),'status':status},(out,err)

def experiment(repo,d):
    executable_data=[]
    rows=[]
    store=[]
    payloads=None
    target=d/'target'
    work=d/'source'
    env={k:v for k,v in os.environ.items() if not k.startswith(('RUST','CARGO_'))}
    flags='--remap-path-prefix='+str(d)+'=/experiment'
    env.update(CARGO_TARGET_DIR=str(target),CARGO_NET_OFFLINE='true',CARGO_INCREMENTAL='0',
               RUSTFLAGS=flags, CARGO_TERM_COLOR='never')
    build=['cargo','build','--locked','--offline','--jobs','2','--bin',NAME]
    setup={'commands':CASES,'build':build,'profiles':['dev','release'],
           'inputs':INPUTS,'rustc':cmd(['rustc','-vV']).stdout.decode().strip(),
           'cargo':cmd(['cargo','-V']).stdout.decode().strip(),
           'incremental':False,'remap':'temporary root to /experiment'}
    for ci,rev in enumerate(REVS):
        files,inputs=read_sources(repo,rev)
        if payloads is None:payloads=inputs
        require(inputs==payloads,'changed fixtures')
        if ci:require(set(store[0])==set(files),'different file sets')
        store.append(files)
        for path,raw in files.items():
            dest=work/path
            require(dest.resolve().is_relative_to(work),path)
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(raw)
        for ri,profile in enumerate(setup['profiles']):
            log=cmd(build+(['--release'] if ri else []),cwd=work/'reader',env=env)
            require(b'Compiling clean-peaches-reader v0.1.0' in log.stderr,log.stderr[-350:])
            image=target/('release' if ri else 'debug')/NAME
            raw=image.read_bytes()
            if raw not in executable_data:executable_data.append(raw)
            record={'revision':ci,'profile':profile,'class':executable_data.index(raw),
                    'main_sha256':sha(raw),'length':len(raw),'events':{}}
            for k,argv,j,s in CASES:
                event,(out,err)=watch(image,argv,inputs[j],s,raw)
                record['events'][k]=event
                if k=='edit':
                    doc=json.loads(out)
                    require(doc['implementation']['sha256']==digest(files['checkpoints/changes.sources.sha256']),'change')
                    require(doc['implementation']==doc['after']['request']['derivation']['implementation'],'carried')
                    require(doc['parent_request_sha256']==digest(inputs[0]),'parent')
                    require([int(doc[x]['work']['reading']) for x in ('before','after')]==[4,3],'reading')
                if k=='info':
                    doc=json.loads(out)
                    require(doc['checker_subject']==digest(files['checkpoints/named-receipts.sources.sha256']),'named')
                    require(doc['receipt_sha256']==digest(inputs[1]),'state bytes')
                if k=='control':
                    require(b'Unknown edit' in err and b'CHANGES.md' in err,err)
                    require((b'docs/chapters/CHANGES.md' in err)==(ci>0),'wrong revision group')
            rows.append(record)
            require(image.read_bytes()==raw,'static bytes changed')
        require(all((work/p).read_bytes()==v for p,v in files.items()),'source mutation')
    require(store[1]==store[2],'later projected trees')
    require({k for k in store[0] if store[0][k]!=store[1][k]}=={'reader/src/change.rs'},'scope')
    require([r['class'] for r in rows]==[0,1,2,3,2,3],'different image partition')
    for k in ('edit','info','control'):
        seen={(r['events'][k]['stdout_b64'],r['events'][k]['stderr_b64']) for r in rows}
        require(len(seen)==(2 if k=='control' else 1),k)
    return {'schema':'which-reader/1','setup':setup,'revisions':REVS,
            'fixtures_b64':list(map(b64,payloads)),
            'source_files':[{k:sha(v) for k,v in s.items()} for s in store],'builds':rows}
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Supply a local lean-peaches Git clone')
    with tempfile.TemporaryDirectory(prefix='peaches-who-') as td:
        print(json.dumps(experiment(Path(sys.argv[1]).resolve(),Path(td)),indent=2,sort_keys=True))
