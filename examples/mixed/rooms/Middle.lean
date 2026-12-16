import Traces

/-! At the threshold, the two central cuts exchange their endpoints
with the original outside gaps, while retaining different full lists. -/
namespace LostDigits
open Finset Seven BinarySlices.Ticket

def middle (m t : ℕ) := Icc (2*m+1-t) (2*m+t)
def inner (m t : ℕ) := Icc (2*m+2-t) (2*m+t-1)

theorem trim {s : Finset ℕ} {a b e : ℕ} (cost : (Icc a b ∩ s).card ≤ e) :
    stretch e s (s \ Icc a b) := by
  have eq : s \ (s \ Icc a b) = Icc a b ∩ s := by ext x; simp; tauto
  refine ⟨⟨sdiff_subset,by rw [eq]; exact cost⟩,?_⟩
  rw [eq]
  intro u v hu hv x _ l r hx
  exact (mem_sdiff.mp hx).2 (mem_Icc.mpr
    ⟨(mem_Icc.mp (mem_inter.mp hu).1).1.trans l,r.trans (mem_Icc.mp (mem_inter.mp hv).1).2⟩)

theorem replace_pair {q a b c d : ℕ} {base : Finset ℕ}
    (ha : a ∈ base) (hb : b ∈ base) (hc : c ∈ base) (hd : d ∈ base)
    (ab : a ≠ b) (cd : c ≠ d) (ac : a ≡ c [MOD q]) (bd : b ≡ d [MOD q]) :
    hist q (base \ {a,b}) = hist q (base \ {c,d}) := by
  have sub : ({a,b} : Finset ℕ) ⊆ base := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have sub' : ({c,d} : Finset ℕ) ⊆ base := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  funext r
  let f := fun x : ℕ => if x % q = r then 1 else (0:ℕ)
  have eq := (sum_sdiff (f:=f) sub).trans (sum_sdiff (f:=f) sub').symm
  have left : f a = f c := by unfold f; rw [show a%q = c%q from ac]
  have right : f b = f d := by unfold f; rw [show b%q = d%q from bd]
  rw [sum_pair ab,sum_pair cd,left,right] at eq
  exact Nat.add_right_cancel eq

theorem centered {m t q d : ℕ} (p : 2 ≤ t) (tm : t ≤ m) (room : 2*t ≤ d+2)
    (hit : 2*m ≡ t [MOD q]) :
    ∃ r s, stretch d (row m 0) r ∧ stretch d (row m 2) s ∧ r ≠ s ∧
      (row m 0 \ r).card = 2*t-2 ∧ (row m 2 \ s).card = 2*t-2 ∧
      hist q r = hist q s := by
  have hm : 2 ≤ m := by omega
  let l := 2*m+1-t
  let h := 2*m+t
  let base := full m \ inner m t
  have A : holes m 0 = {1,4*m} := by simp [holes,left,right]
  have C : holes m 2 = {2*m,2*m+1} := by
    have e : right m 2 = 2*m+1 := by norm_num [right,left]; omega
    simp [holes,e,left]
  have left : inner m t ∩ row m 0 = inner m t := by
    apply inter_eq_left.mpr
    intro x hx
    have := mem_Icc.mp hx
    rw [row,A,mem_sdiff,full,mem_range,mem_insert,mem_singleton]
    omega
  have inside : holes m 2 ⊆ middle m t := by
    rw [C]
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rw [middle,mem_Icc]
    omega
  have right : middle m t ∩ row m 2 = middle m t \ holes m 2 := by
    ext x
    simp only [mem_inter,row,mem_sdiff,full,mem_range,middle,mem_Icc,C,mem_insert,mem_singleton]
    omega
  have a : (inner m t ∩ row m 0).card = 2*t-2 := by
    rw [left,inner,Nat.card_Icc]; omega
  have c : (middle m t ∩ row m 2).card = 2*t-2 := by
    rw [right,card_sdiff_of_subset inside,Seven.size hm,middle,Nat.card_Icc]; omega
  have r : row m 0 \ inner m t = base \ {1,4*m} := by
    unfold base row
    rw [A]
    ext; simp only [mem_sdiff]; tauto
  have s : row m 2 \ middle m t = base \ {l,h} := by
    ext x
    have u : x ∈ holes m 2 → x ∈ middle m t := fun z => inside z
    unfold base row
    simp only [mem_sdiff,mem_insert,mem_singleton]
    have v : x ∈ middle m t ↔ x ∈ inner m t ∨ x = l ∨ x = h := by
      simp only [middle,inner,mem_Icc,l,h]; omega
    tauto
  have cost (u v : Finset ℕ) : u \ (u \ v) = v ∩ u := by ext; simp; tauto
  refine ⟨_,_,trim (s:=row m 0) (a.trans_le (show 2*t-2 ≤ d by omega)),
    trim (s:=row m 2) (c.trans_le (show 2*t-2 ≤ d by omega)),?_,?_,?_,?_⟩
  · intro e
    have one : 1 ∈ row m 2 \ middle m t := by
      simp only [row,C,mem_sdiff,full,mem_range,middle,mem_Icc,mem_insert,mem_singleton]; omega
    unfold middle at one
    rw [← e] at one
    have bad := (mem_sdiff.mp one).1
    simp [row,A] at bad
  · rw [cost]; exact a
  · rw [cost]; exact c
  change hist q (row m 0 \ inner m t) = hist q (row m 2 \ middle m t)
  rw [r,s]
  have ll : l ≡ 1 [MOD q] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl t)
    rw [show l+t = 2*m+1 by unfold l; omega,add_comm 1 t]
    exact hit.add_right 1
  have hh : 4*m ≡ h [MOD q] := by
    rw [show 4*m = 2*m+2*m by omega]
    exact hit.add_left _
  apply replace_pair _ _ _ _ (by omega) (by unfold h l; omega) ll.symm hh <;>
    simp only [base,inner,l,h,full,mem_sdiff,mem_range,mem_Icc] <;> omega
end LostDigits
