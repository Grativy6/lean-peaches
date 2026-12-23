"""Rows are generated guesses until the Lean equality is checked."""
from pathlib import Path
import json

def emit(data,start,stop):
    name='segment_'+str(start)
    rows=[]
    for k in range(start,stop,2):
        if k==11:
            rows.append('  (0,0)') # covered separately by eleven_exact
        else:
            rec=data[k]
            if not rec['exit']:raise ValueError(k)
            rows.append(f"  ({rec['j']-1},{hex(int(rec['x']))})")
    return f"""def ledger_{start} : List (ℕ × ℕ) := [
"""+',\n'.join(rows)+f"""]

theorem {name} : GoodRange {start} {stop} :=
  checked_batch {start} ledger_{start} (by decide) (by decide) (by decide +kernel)
"""

def group(data,start,stop,stride=16):
    cuts=list(range(start,stop,2*stride))+[stop]
    calls=['segment_'+str(i) for i in cuts[:-1]]
    body='\n'.join(emit(data,a,b) for a,b in zip(cuts,cuts[1:]))
    final=calls.pop(0)
    for c in calls:final=f"({final}.join {c})"
    return """import RecordBatch

namespace Window.High

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 5000
set_option Elab.async false

"""+body+f"""
theorem checked_{start} : GoodRange {start} {stop} :=
  {final}

end Window.High
"""

def source(cells):
    return {'Rows'+str(start)+'.lean':group(cells,start,stop)
            for start,stop in [(9,257),(257,513),(513,769),(769,1025)]}

if __name__=="__main__":
    from survey import search
    cells={r['k']:r for r in search(1023)}
    for name,content in source(cells).items():
        path=Path(__file__).resolve().with_name(name)
        if not path.exists():
            with path.open('xb') as out:out.write(content.encode())
        if path.read_bytes()!=content.encode():raise ValueError(name)
        print('PASS',name)
