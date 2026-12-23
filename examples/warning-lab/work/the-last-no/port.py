"""Reconstruct the compatibility copy from the original. Never modify the handoff."""
from pathlib import Path
from hashlib import sha256
import difflib,sys
here=Path(__file__).resolve().parent
orig=here/'handoff'/'EarnedShelf.lean'
if sha256(orig.read_bytes()).hexdigest()!='9abfb52cec20202cd385dd495fa13768b6c0a66d4ed8bc8e8c43e974dc494775':
    raise ValueError("Different handoff")
s=orig.read_text()
out=s
for x,y,n in [
    ('  simpa only [hits, opposite, List.length_append] using (List.filter_append_perm b r).length_eq',
     '  unfold hits opposite\n  simpa only [List.length_append] using (List.filter_append_perm b r).length_eq',1),
    ('@cons₂ u v a sub ih','@cons_cons u v a sub ih',1),
    ('by simp [shelf, hits, blank]','by\n    have empty : r.filter blank = [] := List.filter_eq_nil_iff.mpr (by simp [blank])\n    simp [shelf, hits, empty]',1),
    ('if_pos','ite_eq_left',3),('if_neg','ite_eq_right',1)]:
    if out.count(x)!=n:raise ValueError(x)
    out=out.replace(x,y)
raw=out.encode()
f=here/'EarnedShelf.lean'
if not f.exists() and '--create' in sys.argv:
    with f.open('xb') as fp:fp.write(raw)
if f.read_bytes()!=raw:raise ValueError('Compatibility copy differs')
print(''.join(difflib.unified_diff(s.splitlines(True),out.splitlines(True),fromfile='handoff/EarnedShelf.lean',tofile='EarnedShelf.lean')),end='')
print('PASS original and compatibility copy',sha256(raw).hexdigest())
