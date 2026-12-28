import GoodPositions

namespace Orchard
open Finset
variable {f : Reading} {B a r n i j : ℕ} {s E : Finset ℕ}

def usable (f : Reading) (B : ℕ) (E : Finset ℕ) :=
  ∀ s⊆E, preserves f B (value s)
def thick (T : ℕ → Prop) := ∀ k L, ∃ a, k≤a ∧ ∀ i, a ≤ i → i<a+L → T i
def unrestricted (f : Reading) (B : ℕ) (T : ℕ → Prop) :=
  ∀ s : Finset ℕ, (∀ i∈s, T i) → preserves f B (value s)

theorem fresh (input : cover f) (B n L : ℕ) : ∃ a, n≤a ∧ block f B a L := by
  obtain ⟨c,start,missing,h⟩ := input
  let m := start B+n+3*((c B+1)*L)
  have ⟨le,test⟩ := h B m (by unfold m;omega)
  obtain ⟨a,l,_,ok⟩ := stretch (L:=L) test (by
    have := Nat.mul_le_mul_right L (Nat.add_le_add_right le 1)
    unfold m at *
    omega)
  exact ⟨a,by unfold m at l;omega,ok⟩

theorem chunk (h : s⊆Ico a (a+r)) : ∃ t<2^r, value s=2^a*t := by
  let clean := s.image (fun i => i-a)
  have closed : ∀ i∈clean, i<r := by
    intro j u
    obtain ⟨i,m,rfl⟩ := mem_image.mp u
    have := mem_Ico.mp (h m)
    omega
  refine ⟨value clean,short closed,?_⟩
  unfold value clean
  rw [sum_image,Finset.mul_sum]
  · refine sum_congr rfl ?_
    intro i m
    rw [←pow_add,Nat.add_sub_of_le (mem_Ico.mp (h m)).1]
  · intro x hx y hy e
    have := (mem_Ico.mp (h hx)).1
    have := (mem_Ico.mp (h hy)).1
    dsimp at e
    omega

theorem append (orig : usable f B E) (test : block f (B+value E) a r) :
    usable f B (E∪Ico a (a+r)) := by
  intro s sub x low
  have inside : s \ E ⊆ Ico a (a+r) := by
    intro i hi
    have ⟨mem,no⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (sub mem)).resolve_left no
  obtain ⟨t,small,eq⟩ := chunk inside
  have budget : x+value (s∩E)≤B+value E :=
    Nat.add_le_add low (sum_le_sum_of_subset inter_subset_right)
  have sum : value (s∩E)+value (s \ E)=value s :=
    sum_inter_add_sum_sdiff s E _
  rw [← sum,← add_assoc,eq,test t small _ budget]
  exact orig _ inter_subset_right _ low

theorem infinite_choices (input : cover f) (B : ℕ) :
    ∃ T, thick T ∧ unrestricted f B T := by
  have supply (k : ℕ) (E : Finset ℕ) := fresh input (B+value E) k k
  choose atPos facts using supply
  let stages : ℕ → Finset ℕ := Nat.rec ∅ (fun k E =>
    E∪Ico (atPos k E) (atPos k E+k))
  have extend (k : ℕ) : stages (k+1)=stages k∪Ico (atPos k (stages k)) (atPos k (stages k)+k) := rfl
  have mono : Monotone stages := monotone_nat_of_le_succ fun k => by
    rw [extend]
    exact subset_union_left
  have ok (k : ℕ) : usable f B (stages k) := by
    induction k with
    | zero =>
      intro s h i _
      have e : s=∅ := subset_empty.mp h
      simp [e,value]
    | succ k ih =>
      rw [extend]
      exact append ih (facts k _).2
  let T := fun i => ∃ k, i∈stages k
  refine ⟨T,?_,?_⟩
  · intro k L
    let j := k+L
    refine ⟨atPos j (stages j),le_trans (by unfold j;omega) (facts j _).1,?_⟩
    intro i lo hi
    refine ⟨j+1,?_⟩
    rw [extend]
    exact mem_union.mpr (Or.inr (mem_Ico.mpr ⟨lo,by unfold j at *;omega⟩))
  · have bounded (s : Finset ℕ) (h : ∀ i∈s, T i) : ∃ k, s⊆stages k := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0,empty_subset _⟩
      | @insert x s _ ih =>
        obtain ⟨m,p⟩ := h x (mem_insert_self x s)
        obtain ⟨n,q⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
        exact ⟨max m n,insert_subset (mono (le_max_left m n) p)
          (q.trans (mono (le_max_right m n)))⟩
    intro s h
    obtain ⟨i,sub⟩ := bounded s h
    exact ok i s sub

end Orchard
