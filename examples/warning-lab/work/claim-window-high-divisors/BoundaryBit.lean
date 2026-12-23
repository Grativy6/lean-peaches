import Boundary
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {t x y d : ℕ}

theorem quarter_extra (p : 1≤t) (ox : Odd x) (oy : Odd y)
    (no : mark t x y%4=0) (tie : x≡y [MOD 2^d]) :
    tied (t+2) (2^t) x y (t+2+(2*t+2)+d) := by
  have cap : 2*2^t ≤ (2:ℕ)^(t+2) := by
    rw [←Nat.pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨a,A⟩ := quarter_more p ox oy no
  obtain ⟨b,B⟩ := (cast_same d _ _).mpr tie
  rw [tied,←cast_same,Nat.cast_mul,Nat.cast_mul,
    open_count (by omega : 1≤t+2) cap ox.pos,open_count (by omega : 1≤t+2) cap oy.pos,
    pow_add,pow_add (2:R) (t+2)]
  refine ⟨(x:R)*y*a*b,?_⟩
  rw [B] at A
  linear_combination (2:R)^(t+2)*x*y*A

theorem boundary_bit (p : 1≤t) (ox : Odd x) (oy : Odd y)
    (first : splitAtBit x y d) :
    tied (t+2) (2^t) x y (t+2+2*t+d+1) ∧
    (¬tied (t+2) (2^t) x y (t+2+2*t+d+2) ↔ mark t x y%4=2) := by
  rcases mark_cases t ox oy with h|h
  · have z := quarter_extra p ox oy h first.1
    rw [show t+2+(2*t+2)+d=t+2+2*t+d+2 by omega] at z
    exact ⟨Nat.ModEq.of_dvd (Nat.pow_dvd_pow _ (by omega)) z,iff_of_false
      (not_not.mpr z) (by omega)⟩
  have cap : 2*2^t ≤ (2:ℕ)^(t+2) := by
    rw [←Nat.pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega)
  have f := (exact_bit (by omega) cap ox oy (quarter_one p ox oy h) d).mpr first
  rw [show t+2+(2*t+1)+d=t+2+2*t+d+1 by omega] at f
  exact ⟨f.1,iff_of_true f.2 h⟩

theorem parity_checks : splitAtBit 3 1 1 ∧ mark 1 3 1%4=2 ∧ mark 2 3 1%4=0 ∧
    splitAtBit 5 1 2 ∧ mark 1 5 1%4=0 ∧ mark 2 5 1%4=2 := by
  unfold splitAtBit mark toll;decide +kernel

end Window.High
