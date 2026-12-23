"""Six implications. The first shares one checked coefficient list with the doubles."""
import math
from build import code,header,save,write,json
def make():
    a=17
    steps=[]
    text=header("Family2Part2")
    for q,t in [(953,4),(103,3),(613,3),(3673,3),(38737,2),(5441,4)]:
        if pow(2,a*t,q)!=1:raise ValueError(q)
        holes=[pow(2,a*r,q) for r in range(1,t)]
        steps.append(dict(a=a,q=q,t=t,holes=holes))
        if q!=953:text+=f'theorem modPrime{q} : Nat.Prime {q} := by norm_num\n\n'
        for h in holes:
            if (q,h)!=(953,952):text+=code["declaration"](q,h)+"\n"
        a*=t
    save('MissingSteps',text)
    write("links.json",json.dumps(steps,indent=1))
    text=header('MissingSteps').replace('import MissingSteps','import MissingSteps\nimport DivisorRule')
    for row in steps:
        q,t,a,targets=row['q'],row['t'],row['a'],row['holes']
        text+=f'theorem force{a} '+'{b n : ℕ} (h : ways n 16=2^b) '+f'(u : {a}∣b) : {a*t}∣b := by\n'
        text+=f'  apply next_factor (A:={a}) (t:={t}) (q:={q}) h u (by decide) (by decide +kernel)\n'
        text+=f'  intro i lo hi eq\n  have opts : '+ ' ∨ '.join('i='+str(i) for i in range(1,t))+' := by omega\n'
        text+='  rcases opts with '+'|'.join('rfl' for _ in targets)+'\n'
        for i,z in enumerate(targets,1):
            text+=f'  · exact no_row modPrime{q} reject{q}_{z} reject{q}_{z}_checked n\n      (eq.trans (by decide +kernel))\n'
        text+='\n'
    save('Steps',text)
    print('PASS 6 links, 13 missing residues, 12 new certificates')
if __name__=="__main__":make()
