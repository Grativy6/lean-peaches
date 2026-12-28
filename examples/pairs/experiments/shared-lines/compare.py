"""Two readers and an editable Crab Apples record. Python 3.11+, rustc, no crates.
Call run from the basket-specific check.py. Run without arguments to compare
the current sources to the retained evidence. --record creates new files only."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,subprocess,json,sys,itertools,os,platform
if not __debug__:raise SystemExit("Keep checks enabled")
def sha(raw):return hashlib.sha256(raw).hexdigest()
def stream(rows):return ''.join(' '.join(map(str,r))+'\n' for r in rows).encode('ascii')
def first(a,b):
    for i,(u,v) in enumerate(itertools.zip_longest(a,b),1):
        if u!=v:raise ValueError(f'First disagreement at canonical row {i}. Python {u!r}, Rust {v!r}.')
def run(path,spec,build,control,casekey):
    k=Path(path).resolve().parent
    out=k/'CRAB-APPLES.json'
    if sys.argv[1:] not in ([],['--record']):raise SystemExit('Use no arguments to replay')
    writing=bool(sys.argv[1:])
    paths=[k/'check.py',k/'reader.rs',Path(__file__).resolve()]
    pins={f.name:sha(f.read_bytes()) for f in paths}
    print('Sources',json.dumps(pins,sort_keys=True))
    print('Runtime',platform.python_version(),subprocess.check_output(['rustc','--version'],text=True).strip())
    rows=sorted(build())
    assert rows and all(isinstance(v,int) for r in rows for v in r)
    assert len({tuple(r[:casekey])for r in rows})==len(rows)
    ref=stream(rows)
    digest=sha(ref)
    assert (k/'CARD.md').exists()
    with TemporaryDirectory(prefix='compare-b-') as tmp:
        exe=Path(tmp)/('readers.exe' if os.name=='nt' else 'readers')
        for opt in (0,3):
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                '-C',f'opt-level={opt}',str(k/'reader.rs'),'-o',str(exe)],check=True,timeout=90)
            proc=subprocess.run([str(exe)],check=True,capture_output=True,timeout=90,cwd=tmp)
            assert not proc.stderr and proc.stdout.endswith(b'\n')
            raw=proc.stdout
            observed=[tuple(map(int,t.split())) for t in raw.splitlines()]
            assert raw==stream(observed),'Unexpected encoding or framing in Rust'
            rust=sorted(observed)
            first(rows,rust)
            assert ref==stream(rust)
            print('PASS identical sorted numeric rows',len(rows),'Rust opt',opt,'digest',digest)
    control(rows)
    bad=list(rows)
    idx=len(bad)//3
    bad[idx]=bad[idx][:-1]+(bad[idx][-1]+1,)
    try:first(rows,bad)
    except ValueError as err:
        assert f'row {idx+1}.' in str(err)
        print('REJECT altered result.',err)
    else:raise AssertionError('Reader accepted altered row')
    card=dict(spec,status='Match',digest=digest)
    evidence=dict(row_count=len(rows),serialization='numeric tuple order, ASCII decimal, spaces and one LF per row',
       sources=pins,digest=digest)
    if writing:
        template=k.parents[1]/'pear-workshop-1225/crab-apples/Crab-Apples.html'
        html=template.read_text(encoding='utf8')
        marker='<script id="saved" type="application/json">'
        before,tail=html.split(marker)
        after=tail.split('</script>',1)[1]
        html=before+marker+json.dumps(card,ensure_ascii=True).replace('<',r'\u003c')+'</script>'+after
        new={out:(json.dumps(card,indent=2,ensure_ascii=False)+'\n').encode(),
             k/'inputs.json':(json.dumps(evidence,indent=2)+'\n').encode(),
             k/'CRAB-APPLES.html':html.encode()}
        assert all(not f.exists() for f in new),'Keep earlier records. Use a new basket to record again.'
        for f,raw in new.items():
            with f.open('xb')as p:p.write(raw)
    saved=json.loads((k/'inputs.json').read_bytes())
    assert saved==evidence,'Comparison ran but the stored source or result pins differ. Preserve both versions.'
    assert json.loads(out.read_bytes())==card
    html=(k/'CRAB-APPLES.html').read_text(encoding='utf8')
    assert json.loads(html.split('<script id="saved" type="application/json">')[1].split('</script>')[0])==card
    print('PASS carried card, exact source pins and common output',digest)
