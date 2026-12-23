import NoDenominator
namespace Window.Scale
open Window.EvenRoot Window.Turn

def needed (m : ℕ) := if m%2=0 then 1 else part m
def tax (m : ℕ) := if m%2=0 then 0 else bits m
def free (m : ℕ) := 2*m-tax m

theorem cost (m : ℕ) : needed m=2^(tax m) := by
  unfold needed tax part
  split <;> rfl

theorem clears_iff (m s : ℕ) : Clears m s ↔ needed m ∣ s := by
  by_cases e : m%2=0
  · rw [needed,ite_eq_left e]
    exact iff_of_true (lift (even_case e) (one_dvd _)) (one_dvd _)
  rw [needed,ite_eq_right e]
  exact odd_case (by omega)

theorem odd_test (m s : ℕ) {x : ℤ} (xo : Odd x) : At m s x ↔ needed m ∣ s := by
  refine ⟨fun ok => ?_,fun l => covers ((clears_iff m s).mpr l) _⟩
  unfold needed
  split
  · exact one_dvd _
  · exact indispensable (by omega) xo ok

theorem grid_odd (m n : ℕ) : Odd (shift (2*m) n) := by
  unfold shift
  push_cast
  exact ⟨(n:ℤ)-m+1,by ring⟩

theorem grid_test (m s n : ℕ) :
    At m s (shift (2*m) n) ↔ Clears m s := by
  rw [odd_test _ _ (grid_odd m n),clears_iff]

theorem cheapest (m : ℕ) : IsLeast {s : ℕ | 0<s ∧ Clears m s} (needed m) := by
  refine ⟨⟨by rw [cost];positivity,(clears_iff _ _).mpr (dvd_refl _)⟩,?_⟩
  exact fun _ h => Nat.le_of_dvd h.1 ((clears_iff _ _).mp h.2)

theorem budget_ok (m : ℕ) : tax m≤2*m := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [←cost]
  apply Nat.le_of_dvd (Nat.two_pow_pos _)
  rw [←clears_iff]
  intro i _
  rw [old_power,Nat.cast_pow,Nat.cast_ofNat]
  exact dvd_mul_right _ _

theorem scale_eq (m : ℕ) : D m=(needed m:ℤ)*2^free m := by
  rw [cost,Nat.cast_pow,Nat.cast_ofNat,←pow_add,free,
    Nat.add_sub_of_le (budget_ok m),old_power]

theorem kept {m : ℕ} (x : ℤ) : (2:ℤ)^free m ∣ H m x := by
  obtain ⟨w,h⟩ := covers ((clears_iff m (needed m)).mpr (dvd_refl _)) x
  rw [scale_eq,mul_assoc] at h
  refine ⟨w,mul_left_cancel₀ ?_ h⟩
  rw [cost]
  positivity

theorem tight {m : ℕ} {x : ℤ} (odd : m%2=1) (xo : Odd x) :
    ¬ (2:ℤ)^(free m+1) ∣ H m x := by
  obtain ⟨a,oa,eq⟩ := odd_on_grid odd xo
  rintro ⟨u,hu⟩
  have a1 : (m.factorial:ℤ)=(needed m:ℤ)*other m := by
    rw [needed,ite_eq_right (by omega),←Nat.cast_mul,split_factorial]
  have even : (2:ℤ) ∣ a := by
    refine ⟨(other m:ℤ)*u,?_⟩
    apply mul_left_cancel₀ (positive_scale m).ne'
    rw [←eq,hu,pow_succ,a1,scale_eq];ring
  rw [Int.odd_iff] at oa
  omega

theorem extra_unit {m : ℕ} (pos : 0<m) (even : m%2=0) :
    needed m=1 ∧ tax m=0 ∧ free m=2*m ∧ 0<free m := by
  simp [needed,tax,free,even,pos]

end Window.Scale
