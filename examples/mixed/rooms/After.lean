import FourLost

/-! The comparison persists at every positive multiple of six visits.
The intact square score ceases to stand in for seven counts after one loss. -/
namespace LostDigits
open Finset Seven BinarySlices.Ticket

theorem opposite {m : ℕ} (hm : 16 ≤ m) (h : m%10 = 4) :
    hist 10 (row m 1 \ Icc 8 9) = hist 10 (row m 2 \ Icc 3 4) := by
  let B : Finset ℕ := {3*m+1,m,8,9}
  let C : Finset ℕ := {3,4,2*m,2*m+1}
  have b : row m 1 \ Icc 8 9 = full m \ B := by
    ext x
    simp only [row,b_holes,B,mem_sdiff,mem_insert,mem_singleton,mem_Icc,full,mem_range]; omega
  have c : row m 2 \ Icc 3 4 = full m \ C := by
    ext x
    simp only [row,c_holes,C,mem_sdiff,mem_insert,mem_singleton,mem_Icc,full,mem_range]; omega
  have b' : B ⊆ full m := by
    intro x hx
    simp only [B,mem_insert,mem_singleton] at hx
    rw [full,mem_range]; omega
  have c' : C ⊆ full m := by
    intro x hx
    simp only [C,mem_insert,mem_singleton] at hx
    rw [full,mem_range]; omega
  rw [b,c]
  funext r
  let f := fun x : ℕ => if x % 10 = r then 1 else (0:ℕ)
  have same := (sum_sdiff (f:=f) b').trans (sum_sdiff (f:=f) c').symm
  have eq : ∑ x ∈ B, f x = ∑ x ∈ C, f x := by
    unfold B C
    simp (disch := simp only [mem_insert,mem_singleton]; omega) only [sum_insert,sum_singleton]
    unfold f
    rw [show (3*m+1)%10 = 3%10 by omega,h,
      show (2*m)%10 = 8%10 by omega,show (2*m+1)%10 = 9%10 by omega]
  rw [eq] at same
  exact Nat.add_right_cancel same

theorem ten_limit (n d : ℕ) : reads 10 (6*n+4) d ↔ d ≤ 1 := by
  constructor
  · intro good
    by_contra! bad
    have hm : 16 ≤ 2^(6*n+4) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 6*n+4 by omega)
    rcases Seven.phase n with h|h
    · obtain ⟨r,s,a,b,_,_,_,eq⟩ := centered (m:=2^(6*n+4)) (t:=2) (d:=d) (q:=10)
        (by decide) (by omega) (by omega) (by unfold Nat.ModEq; omega)
      exact (by decide : (0:Model) ≠ 2)
        ((reads_iff ..).mp good 0 2 r s (blind n 0 2) a b eq)
    apply (by decide : (1:Model) ≠ 2)
    refine (reads_iff ..).mp good 1 2 _ _ (blind n 1 2) (trim ?_) (trim ?_)
      (opposite hm (by omega)) <;> apply (card_le_card inter_subset_left).trans <;>
      rw [Nat.card_Icc] <;> omega
  intro h
  exact (total 1 5 d (by decide)).mpr ⟨by decide,by decide,by norm_num; omega,by omega⟩
    (6*n+4) (by omega)

def squares7 (s : Finset ℕ) := (∑ x ∈ s, x^2) % 7

theorem square_break (n : ℕ) :
    let m := 2^(6*n+4)
    ∃ r s, stretch 1 (row m 0) r ∧ stretch 1 (row m 1) s ∧
      (row m 0 \ r).card = 1 ∧ (row m 1 \ s).card = 1 ∧
      squares7 r = 1 ∧ squares7 s = 1 ∧ hist 7 r ≠ hist 7 s := by
  let m := 2^(6*n+4)
  have hm : 16 ≤ m :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 6*n+4 by omega)
  have ten' : 10 ∈ row m 0 := by simp [row,holes,left,right,full]; omega
  have fourteen : 14 ∈ row m 1 := by
    simp only [row,b_holes,mem_sdiff,full,mem_range,mem_insert,mem_singleton]; omega
  have a := single (by decide : 1 ≤ 1) (row m 0) 10
  have b := single (by decide : 1 ≤ 1) (row m 1) 14
  have cost {x : ℕ} {s : Finset ℕ} (hx : x ∈ s) : (s \ s.erase x).card = 1 := by
    have e : s \ s.erase x = {x} := by
      ext y
      simp only [mem_sdiff,mem_erase,mem_singleton]
      by_cases h : y = x <;> simp [h,hx]
    rw [e,card_singleton]
  refine ⟨_,_,a,b,cost ten',cost fourteen,?_,?_,?_⟩
  · have p : stamp 7 m 0 = 3 := (three_values n).1
    unfold squares7
    unfold stamp at p
    rw [← add_sum_erase _ _ ten'] at p
    norm_num at p
    omega
  · have p : stamp 7 m 1 = 1 := (three_values n).2.1
    unfold squares7
    unfold stamp at p
    rw [← add_sum_erase _ _ fourteen] at p
    norm_num at p
    omega
  intro eq
  exact (by decide : (0:Model) ≠ 1)
    ((reads_iff ..).mp (seven_safe n 1 (by decide)) 0 1 _ _ (blind n 0 1) a b eq)
end LostDigits
