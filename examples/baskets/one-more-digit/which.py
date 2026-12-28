"""Check the claimed source and the observed reader separately in disposable Cargo builds."""
from compare import *
def sources():
    return [here/x for x in ('which.py','compare.py','clocks.py')]+[p for b in [79,80]for p in files(b)[2:]]
def fingerprint(s):return hashlib.sha256(s).hexdigest()
def probes():
    # Both accept their own frozen ledger. Use independently calculated response bytes.
    good=[table(b)[0][0]for b in (79,80)]
    return [(s.encode(),v.encode())for s,v in good]+[(b'',None)]
def identify(inp,answers):
    passed=[code==0 and reply==expected and not err for (_,expected),(code,reply,err) in zip(inp[:2],answers[:2],strict=True)]
    if passed==[True,False]and answers[1][0]==2:return 79
    if passed==[False,True]and answers[0][0]==2:return 80
    return None
def trial():
    intro=[subprocess.check_output([name,'--version']).decode().strip()for name in ['cargo','rustc']]
    need(all((reader(79)/n).read_bytes()==(reader(80)/n).read_bytes()for n in ['Cargo.toml','Cargo.lock']),'metadata changed')
    need(sha(reader(79)/'dials.rs')!=sha(reader(80)/'dials.rs'),'expected different readers')
    inp=probes()
    logs=[];events=[]
    with TemporaryDirectory()as td:
        root=Path(td)
        def prepare(team,split):
            for b in [79,80]:
                d=team/str(b)
                d.mkdir(parents=True)
                for n in ('Cargo.toml','Cargo.lock','dials.rs'):
                    raw=(reader(b)/n).read_bytes()
                    if split and b==80 and n!='dials.rs':raw=raw.replace(b'dial-reader',b'dials-plus')
                    (d/n).write_bytes(raw)
                    os.utime(d/n,(1700000000,1700000000))
                need(sha(d/'dials.rs')==sha(reader(b)/'dials.rs'),'input drift')
        def build_in(team,folder,b,profile,policy,order,step):
            cwd=team/str(b)
            env=dict(os.environ,CARGO_BUILD_JOBS='2',CARGO_INCREMENTAL='0',RUSTFLAGS='-Dwarnings -C overflow-checks=yes')
            args=['cargo','build','--locked','--offline','--target-dir',str(folder),'--message-format=json']
            if profile:args+=['--release']
            job=subprocess.run(args,cwd=cwd,env=env,check=True,capture_output=True,timeout=180)
            result=[u for u in map(json.loads,job.stdout.splitlines())if u.get('executable')]
            need(len(result)==1,'multiple executables')
            statement=result[0];exe=Path(statement['executable'])
            need(Path(statement['target']['src_path']).resolve()==(cwd/'dials.rs').resolve() and exe.resolve().is_relative_to(folder.resolve()),'unexpected route')
            file=sha(exe)
            answers=[]
            for text,_ in inp:
                proc=subprocess.run([exe],input=text,capture_output=True,timeout=20)
                answers.append((proc.returncode,proc.stdout,proc.stderr))
            need(file==sha(exe),'artifact changed during probes')
            actual=identify(inp,answers)
            need(actual is not None and answers[2]==(2,b'',b'missing row\n'),'no unique fixture behavior')
            record=dict(policy=policy,first=order,level=profile,step=step,source=b,observed=actual,fresh=statement['fresh'],
                        binary=statement['target']['name'],status=[t[0]for t in answers])
            events.append(record)
            logs.append(dict(**record,package=sha(cwd/'Cargo.toml'),sourceHash=sha(cwd/'dials.rs'),exe=file,
                answers=[[code,fingerprint(blob),err.decode().strip()]for code,blob,err in answers]))
            return answers
        for policy in ('shared','isolated','renamed'):
            for start in (79,80):
                team=root/f'{policy}-{start}'
                prepare(team,policy=='renamed')
                for level in (0,3):
                    use=[start,159-start,start]
                    first=None;signature=None
                    for j,b in enumerate(use):
                        out=team/('target-'+str(b)if policy=='isolated'else 'target')
                        response=build_in(team,out,b,level,policy,start,j)
                        if not j:
                            first=response;signature=logs[-1]['exe']
                        events[-1]['sameAsFirst']=signature==logs[-1]['exe']
                        if policy!='shared':
                            need(events[-1]['observed']==b,'separated control failed')
                        if policy=='shared'and events[-1]['observed']!=b:
                            need(events[-1]['observed']==start and response==first and events[-1]['sameAsFirst'],'unexpected mixed result')
    wrong=[x for x in events if x['source']!=x['observed']]
    # Challenge a copy of the proposed answer, even on a host which always rebuilds.
    control=next(i for i,e in enumerate(events)if e['policy']=='isolated')
    trialRows=[x.copy()for x in events];trialRows[control]['observed']=159-trialRows[control]['observed']
    need([i for i,e in enumerate(trialRows)if e['observed']!=events[i]['observed']]==[control],'control')
    return dict(b=80,folder=folders[80],requests=len(events)*len(inp),invalid=len(events),levels=[0,3],
                orders=['forward','reverse'],digest=digest(pack(events).encode()),source={f.relative_to(kit).as_posix():sha(f)for f in sources()},
                control=dict(index=control+1,answer=str(events[control]['observed'])),
                details=dict(versions=intro,probes=[fingerprint(s)for s,_ in inp],events=events,mismatch=len(wrong),logs=logs))
if __name__=='__main__':
    d=trial()
    if '--check'in sys.argv:
        ref=read_json(here/'results/which.json')
        need(ref['source']==d['source'],'inputs changed')
        print('Current mismatches',d['details']['mismatch'],'recorded',ref['details']['mismatch'])
        print('Same observations including Cargo freshness metadata',d['digest']==ref['digest'])
        print('Control comparisons passed. File fingerprints are local to each build.')
    else:sys.stdout.buffer.write(row(d))
