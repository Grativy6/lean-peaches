"""Regenerate all 446 search certificates in memory and compare against Hints.lean.
This script supplies data only. The Lean checker proves why each tree suffices.
"""
from pathlib import Path
from inspect_entry import S,v
from io import StringIO
def allreasons(c):
 D=[[set()for _ in range(6)]for _ in range(546)]
 for x in range(1,273):
  for y in range(x,546-x):
   z=x+y
   for i in {x,y,z}:
    e={x,y,z}-{i}
    col={int(c[j]) for j in e}
    if len(col)==1:D[i][next(iter(col))].add(tuple(sorted(e)))
 return D
def support(c,D,S,i,j):
 return sorted([e for e in D[i][j] if all(t in S for t in e)],key=lambda x:(len(x),x))
D=allreasons(v)
sites={(i,j):support(v,D,S,i,j) for i in S for j in range(6) if int(v[i])!=j}
# T marks the already changed positions. Try each as a pivot. For each
# possible new color, use either disjoint hits or two smaller searches.
# Encode a pivot in 10 bits and a 16-bit offset per color. At each offset
# store a branch flag and successive 10-bit pairs. A branch has a 16-bit
# left-subtree length followed by both subtrees, omitting a repeated child.
from functools import lru_cache
@lru_cache(None)
def rec(T):
 r=5-len(T)
 best=None
 for i in T:
  ch=[];cost=0
  for j in range(6):
   if int(v[i])==j:continue
   edges=[e for e in sites[i,j] if not T.intersection(e)]
   if not edges:break
   used=set();sel=[]
   for e in edges:
    if not used.intersection(e):
     used.update(e);sel.append((e[0],e[-1]))
     if len(sel)>r:break
   if len(sel)<=r: ch.append((j,True,[sel[0]]));cost+=2
   else:ch.append((j,False,sel))
  if len(ch)==5:
   if not cost:best=(cost,i,ch);break
   if best==None or cost<best[0]:best=(cost,i,ch)
 assert best is not None
 cost,i,ch=best
 w=i
 pos=106
 for j,branch,sel in ch:
  assert pos<65536;w|=pos<<(10+16*j)
  w|=int(branch)<<pos;pos+=1
  for a,b in sel:
   w|=a<<pos;pos+=10;w|=b<<pos;pos+=10
   if branch:
    x,n=rec(T|{a})
    if a!=b:y,m=rec(T|{b})
    else:y,m=0,0
    assert n<65536
    w|=n<<pos;pos+=16;w|=x<<pos;pos+=n;w|=y<<pos;pos+=m
 return w,pos
f=StringIO()
if True:
 print('import Gate\nnamespace Mirrors.Gate\nset_option maxRecDepth 8192\nset_option maxHeartbeats 40000000',file=f)
 for k in range(0,546,21):
  print('theorem span'+str(k)+' : ∀ i, '+str(k)+' ≤ i → i < '+str(k+21)+' → locked.testBit i = true → ∃ z, check 5 (ins 0 i) z = true := by',file=f)
  print('  let data : List Nat := ['+','.join(hex(rec(frozenset([j]))[0]) if j in S else '0' for j in range(k,k+21))+']',file=f)
  print('  have h : (List.range 21).all (fun u => root ('+str(k)+'+u) (data[u]?.getD 0)) = true := by decide +kernel +revert',file=f)
  print('  intro i hi hu hl\n  have hs := List.all_eq_true.mp h (i-'+str(k)+') (List.mem_range.mpr (by omega))\n  rw [Nat.add_sub_of_le hi] at hs\n  simp only [root, hl, Bool.not_true, Bool.false_or] at hs\n  exact ⟨_,hs⟩',file=f)
 print('theorem hints (i : Nat) (hi : 0 < i) (hu : i ≤ 545) (hl : locked.testBit i = true) : ∃ z, check 5 (ins 0 i) z = true := by',file=f)
 for k in range(0,546,21):
  print(f'  by_cases e{k} : i < {k+21}\n  · exact span{k} i (by omega) e{k} hl',file=f)
 print('  omega\nend Mirrors.Gate',file=f)
assert f.getvalue() == Path(__file__).with_name("Hints.lean").read_text()
print("All search hints agree.")
