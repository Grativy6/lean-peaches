import OneEdge.Tail
namespace OneEdge.Cut.Tail
open SimpleGraph Finset
open scoped Classical

variable {k : ℕ} (s b : Bool)

def valence (x : C) : ℕ := (core s x).card + if x = 4 then 1 else 0

theorem coreDegree (x : C) : (net k s b).degree (c x) = valence s x := by
  have eq : (net k s b).neighborFinset (c x) =
      (core s x).image (c (k := k)) ∪ (if x = 4 then {p 0} else ∅) := by
    ext v
    rw [mem_neighborFinset]
    rcases v with y|j|u <;> by_cases h : x = 4 <;>
      simp [net,edge,c,p,h]
  have inj : Function.Injective (c (k := k)) := Sum.inl_injective
  rw [← card_neighborFinset_eq_degree,eq,card_union_of_disjoint,card_image_of_injective _ inj]
  · unfold valence
    split <;> simp
  · split <;> simp [c,p]

def back (i : I k) : W k :=
  if i.val = 0 then c 4 else p ⟨i.val-1,by omega⟩

theorem pathDegree (i : I k) : (net k s b).degree (p i) =
    if i.val = k then 3 else 2 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases endp : i.val = k
  · have eq : (net k s b).neighborFinset (p i) = {back i,t false,t true} := by
      ext v
      rw [mem_neighborFinset]
      rcases v with x|j|u
      · unfold back
        split <;> simp [net,edge,c,p,t] <;> grind
      · unfold back
        split <;> simp [net,edge,c,p,t,Fin.ext_iff] <;> omega
      · cases u <;> simp [net,edge,p,t,endp]
    rw [eq,ite_eq_left endp]
    unfold back
    split <;> simp [t,c,p]
  · let j : I k := ⟨i.val+1,by omega⟩
    have eq : (net k s b).neighborFinset (p i) = {back i,p j} := by
      ext v
      rw [mem_neighborFinset]
      rcases v with x|q|u
      · unfold back
        split <;> simp [net,edge,c,p] <;> grind
      · unfold back
        split <;> simp [net,edge,c,p,j,Fin.ext_iff] <;> omega
      · unfold back
        split <;> simp [net,edge,c,p,endp]
    rw [eq,ite_eq_right endp]
    have ne : back i ≠ p j := by
      unfold back
      split <;> simp [c,p,j,Fin.ext_iff]
    simp [ne]

theorem tipDegree (x : Bool) : (net k s b).degree (t x) = if b then 2 else 1 := by
  have eq : (net k s b).neighborFinset (t x) =
      if b then {p (Fin.last k), t (!x)} else {p (Fin.last k)} := by
    ext v
    rw [mem_neighborFinset]
    rcases v with y|j|u
    · cases b <;> simp [net,edge,t,p]
    · cases b <;> simp [net,edge,t,p,Fin.ext_iff]
    · cases b <;> cases x <;> cases u <;> simp [net,edge,t,p]
  rw [← card_neighborFinset_eq_degree,eq]
  cases b <;> simp [p,t]

theorem core_range (x : C) : 2 ≤ valence s x ∧ valence s x ≤ 3 := by decide +revert

theorem bound (k : ℕ) : (net k s b).maxDegree ≤ 3 := by
  apply maxDegree_le_of_forall_degree_le
  rintro (x|i|u)
  · rw [coreDegree]; exact (core_range s x).2
  · rw [pathDegree]; split <;> decide
  · rw [tipDegree]; split <;> decide

def world (k : ℕ) (s b : Bool) : World (W k) :=
  ⟨net k s b,conn s b k,by rw [size]; omega,bound s b k⟩

theorem leafless (k : ℕ) : leafBit (world k s true) = false := by
  rw [plain]
  rintro (x|i|u)
  · change (net k s true).degree (c x) ≠ 1
    rw [coreDegree]
    have := core_range s x
    omega
  · change (net k s true).degree (p i) ≠ 1
    rw [pathDegree]; split <;> decide
  · change (net k s true).degree (t u) ≠ 1
    rw [tipDegree]; decide

theorem leafy (k : ℕ) : leafBit (world k s false) = true := by
  have no : leafBit (world k s false) ≠ false := by
    intro h
    exact (plain _).mp h (t true) (tipDegree (k := k) s false true)
  simpa using no

end OneEdge.Cut.Tail
