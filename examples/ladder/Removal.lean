import Relays

namespace Ladder
open Mixed ExactCut

variable {m g p q : ℕ} {xs ys zs : List ℕ}

theorem can_peel (hm : 4 ≤ m) (h : Checks m g xs) (en : g ≤ endCount m xs)
    (hp : xs.count (3*m) = p) (hq : xs.count (m+1) = q) :
    4*(p+q) ≤ g ∧ (twins m p q).Subperm xs := by
  obtain ⟨_,a,b,c,d⟩ := h.groups
  obtain ⟨_,_,left,right,t,u,v,w,_⟩ := h
  obtain ⟨lo,hi⟩ := guard_pairs hm xs
  unfold endCount at en
  have price : 4*(p+q) ≤ g := by omega
  refine ⟨price,List.subperm_ext_iff.mpr ?_⟩
  intro x hx
  rcases loads hm p q with ⟨_,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12⟩
  rcases ports hx with z|z|z|z|z|z|z|z|z|z|z|z <;> subst x <;> omega

theorem remove (hm : 4 ≤ m) (h : Checks m g xs) (en : g ≤ endCount m xs)
    (hp : xs.count (3*m) = p) (hq : xs.count (m+1) = q)
    (split : (twins m p q ++ zs).Perm xs) : Rule m (g-4*(p+q)) zs := by
  have price := (can_peel hm h en hp hq).1
  have w := loads hm p q
  obtain ⟨lo,hi⟩ := sides hm w
  have len := split.length_eq
  rw [List.length_append,w.length] at len
  have one := split.count_eq 1
  have far := split.count_eq (4*m)
  have a := split.count_eq m
  have b := split.count_eq (3*m+1)
  have l := split.count_eq (2*m)
  have r := split.count_eq (2*m+1)
  have L := perm_count (p:=low m) split
  have H := perm_count (p:=high m) split
  rw [List.count_append,w.a] at one
  rw [List.count_append,w.b] at far
  rw [List.count_append,w.u] at a
  rw [List.count_append,w.v] at b
  rw [List.count_append,w.c] at l
  rw [List.count_append,w.d] at r
  rw [add_count,lo] at L
  rw [add_count,hi] at H
  rcases h with ⟨sz,⟨_,front,back,n,s⟩,x,y,_⟩
  unfold endCount at en
  constructor <;> omega

theorem decompose (hm : 4 ≤ m) (h : Checks m g xs) (en : g ≤ endCount m xs) :
    ∃ p q i j k ys, (∀ x ∈ ys, extra m x) ∧ 4*(p+q)+i+j+k+2*ys.length = g ∧
      xs.Perm (twins m p q ++ pieces m i j k ys) := by
  let p := xs.count (3*m)
  let q := xs.count (m+1)
  obtain ⟨price,sub⟩ := can_peel hm h en (rfl : xs.count (3*m)=p) (rfl : xs.count (m+1)=q)
  have eq := List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.mp sub)
  obtain ⟨i,j,k,zs,ok,cost,t⟩ := assemble hm (remove hm h en rfl rfl eq)
  exact ⟨p,q,i,j,k,zs,ok,by omega,eq.symm.trans (List.Perm.append_left _ t)⟩
end Ladder
