import ExactScale
namespace Window.Scale
open Window.Turn Window.EvenRoot Finset

theorem fitted_row {m : ℕ} (even : m%2=0) (n : ℕ) :
    H m (shift (2*m) n) =
    D m*(Window.Turn.norm m*Window.K.choose n m+2*form m (liftTerm m) (shift (2*m) n)) := by
  rw [←at_falling,H,form,form,form,mul_sum,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i it
  rw [fit_all even i (Nat.le_of_lt_succ (mem_range.mp it)),candidate,half]
  ring

theorem even_bonus {m : ℕ} (pos : 0<m) (even : m%2=0) (n : ℕ) :
    (2:ℤ)^(2*m+1) ∣ H m (shift (2*m) n) := by
  rw [fitted_row even,old_power,pow_succ]
  apply mul_dvd_mul (dvd_refl _)
  apply dvd_add _ (dvd_mul_right _ _)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self (2:ℤ) pos.ne') _) _

def gain (m : ℕ) := free m + if m%2=0 then 1 else 0

theorem on_grid {m : ℕ} (pos : 0<m) (n : ℕ) :
    (2:ℤ)^gain m ∣ H m (shift (2*m) n) := by
  unfold gain
  split
  · next e =>
      rw [(extra_unit pos e).2.2.1]
      exact even_bonus pos e n
  · exact kept _

theorem scale_table :
    (needed 7,needed 8,needed 9,needed 10,needed 11,needed 12)=(16,1,128,1,256,1) ∧
    (gain 7,gain 8,gain 9,gain 10,gain 11,gain 12)=(10,17,11,21,14,25) := by
  decide +kernel

theorem tested_odd {m k t r : ℕ} (odd : m%2=1) (ek : k=2*m)
    (et : needed m=t) (er : free m=r) (s n : ℕ) :
    (At m s (shift k n) ↔ t ∣ s) ∧
    (2:ℤ)^r ∣ H m (shift k n) ∧ ¬(2:ℤ)^(r+1) ∣ H m (shift k n) := by
  rw [ek,←et,←er]
  exact ⟨odd_test _ _ (grid_odd m n),kept _,tight odd (grid_odd _ _)⟩

theorem exact_for_eighteen (s n : ℕ) :
    (At 9 s (shift 18 n) ↔ 128 ∣ s) ∧
    (2:ℤ)^11 ∣ H 9 (shift 18 n) ∧ ¬(2:ℤ)^12 ∣ H 9 (shift 18 n) :=
  tested_odd (m:=9) (by decide) rfl (by decide +kernel) (by decide +kernel) s n

end Window.Scale
