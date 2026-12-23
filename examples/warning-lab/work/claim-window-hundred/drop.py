"""Make the explicitly checkable list of candidates after both readers leave."""
from survey import R,D,Q,ok,root,need
import json
def emit(name,s):
    p=root/(name+'.lean')
    data=(s.rstrip()+'\n\nend Window.Hundred\n').encode()
    if not p.exists():
        with p.open('xb') as f:f.write(data)
    need(p.read_bytes()==data,p)
def start(prev):
    return f"""import {prev}
noncomputable section
namespace Window.Hundred
open Window.Exponents Finset

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 16384
"""
def run():
    cards=json.loads((root/'cells.json').read_bytes())
    out=start("CarryMore")
    follow=""
    previous='initial'
    v=R
    for i,s in enumerate(D['stages']):
        P=int(s['period']);f=s['factor'];j=i+1
        v=[b+P*k for k in range(f) for b in v if all(ok(q,b+P*k)for q in Q[i] if q not in (739,821))]
        need(v[:18]==R,i)
        nextList=f"labels{j}"
        out+=f"""
def {nextList} := initial ++ [{','.join(map(str,v[18:]))}]

theorem cap{j} : carryMore group{j} {P} {f} {previous} {nextList} = true :=
  by decide +kernel
"""
        member="(List.mem_cons_self ..)"
        for _ in range(i):member=f"(List.mem_cons_of_mem _ {member})"
        follow+=f"""  have p{j} : b%{P*f} ∈ {nextList} :=
    next_screen h {'h.1' if not i else 'p'+str(i)} (by decide) (by decide) rfl
      {member} (by decide +kernel) cap{j}
"""
        previous=nextList
    need(set(v[18:])==set(map(int,cards['pair'])),'terminal residues')
    out+="""
theorem survivors {b : ℕ} (h : keep coreIDs b) : b%ceiling ∈ labels17 := by
"""+follow+"""  exact p17

theorem new_five : labels17.length=23 ∧ labels17.toFinset.card=23 ∧
    ∀ b∈labels17, b<ceiling ∧ b%period∈initial ∧
      (if b∈initial then failures b=[] else (failures b).toFinset={739,821}) :=
  by decide +kernel

theorem joint_period : fitsPeriod monitors ceiling=true := by decide +kernel
"""
    emit("FiveMore",out)
    out=start("FiveMore")
    single=sorted((int(q),int(b)) for q,b in cards["witnesses"].items())
    out+="\ndef certs : List (ℕ × ℕ) := [\n  "+",\n  ".join(f'({q},{b})' for q,b in single)+"]\n"
    out+="""
theorem roster : coreIDs.card=169 ∧ 739∉coreIDs ∧ 821∉coreIDs ∧
    monitors.length=171 ∧ (certs.map Prod.fst).toFinset=coreIDs := by decide +kernel

theorem single_witnesses : ∀ c∈certs, c.2%period∈initial ∧
    c.2%ceiling∉initial ∧ failures c.2=[c.1] := by decide +kernel
"""
    emit("SingleFailures",out)
    print('PASS two removed,',len(v)-18,'new aliases and',len(single),'single controls')
if __name__=='__main__':run()
