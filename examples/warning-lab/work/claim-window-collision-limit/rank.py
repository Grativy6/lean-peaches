"""Copy the generic countdown into its own Std module for Lean 4.37.
The pinned 4.24 run imports the intact original study instead."""
from pathlib import Path
import hashlib
here=Path(__file__).resolve().parent
p=here/'bench'/'BreakIt.lean'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='76a1d9d75b6c66039e55e5cd79a54aa0e320f50b430b2a1ae641fefed8a26cad'
first='namespace BreakIt.Rank'
last='end BreakIt.Rank'
q=p.read_text()
s=q[q.index(first):q.index(last)+len(last)]
assert s.count('| more {s t} :')==1
s=s.replace('| more {s t} :','| more {s t : S} :')
header="""import Std

-- BreakIt.lean · Christopher D. Pang with Hearthline · 22 December 2026
-- Only BreakIt.Rank. One binder type made explicit for 4.37. See rank.py.

"""
p=here/'Countdown.lean'
out=(header+s+'\n').encode()
if not p.exists():
    with p.open('xb') as f:f.write(out)
assert p.read_bytes()==out
print('PASS generic countdown',hashlib.sha256(out).hexdigest())
