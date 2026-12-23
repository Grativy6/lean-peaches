import Horner
namespace Window.Turn

def purePower (k : ℕ) := liftX k [1]

theorem pure_value (k : ℕ) (x : ℤ) : value x (purePower k)=x^k := by
  simp [purePower,lift_value,value]

set_option maxHeartbeats 1200000 in
theorem through23 :
    ∀ i : Fin 22, passes 1 (minus (original (i.val+2)) (purePower (i.val+2)))=true := by
  decide +kernel

theorem positive_all {k : ℕ} {x : ℤ} (lo : 2≤k) (hi : k≤23) (pos : 0<x) :
    x^k<poly k x := by
  have h := above (by decide) (by omega : 1≤x) (through23 ⟨k-2,by omega⟩)
  change 0 < value x (minus (original (k-2+2)) (purePower (k-2+2))) at h
  rwa [Nat.sub_add_cancel lo,minus_value,original_value,pure_value,sub_pos] at h

theorem falls : passes 1102 (minus (purePower 24) (original 24))=true := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem before : ∀ i : Fin 1102, (i.val:ℤ)^24<value i.val (original 24) := by
  decide +kernel

theorem crossing {x : ℤ} (pos : 0≤x) :
    (x^24<poly 24 x ↔ x≤1101) ∧ (poly 24 x<x^24 ↔ 1102≤x) := by
  by_cases h : 1102≤x
  · have p := above (by decide) h falls
    rw [minus_value,original_value,pure_value,sub_pos] at p
    omega
  have p := before ⟨x.toNat,by omega⟩
  change (x.toNat:ℤ)^24 < value x.toNat (original 24) at p
  rw [Int.toNat_of_nonneg pos,original_value] at p
  omega

theorem first_flip {n : ℕ} (lo : 24≤n) :
    (shift 24 n ^ 24 < norm 24 * Window.K.ways n 24 ↔ n≤561) ∧
    (norm 24 * Window.K.ways n 24 < shift 24 n ^ 24 ↔ 562≤n) := by
  rw [←at_center]
  have h := crossing (by unfold shift;omega : 0≤shift 24 n)
  unfold shift at *
  omega

end Window.Turn
