import Cleared
namespace Window.Settling
open Window.K Window.Warning Window.Census Window.Cover Window.Samples Window.Block
open Polynomial Finset

def Near (k y q n : ℕ) : Prop :=
  (2:ℤ)^q ∣ (cleared k).eval (n:ℤ) - (k.factorial:ℤ)*y ∧
  (2:ℤ)^q ∣ (cleared k).derivative.eval (n:ℤ)

def Critical (k : ℕ) (y : ℕ → ℕ) : Prop := ∀ q : ℕ, ∃ n, Near k (y q) q n

theorem near_change {k y q n z : ℕ} (h : Near k y q n) (eq : y ≡ z [MOD 2^q]) :
    Near k z q n := by
  rw [Nat.modEq_iff_dvd] at eq
  push_cast at eq
  refine ⟨?_,h.2⟩
  exact (dvd_sub h.1 (dvd_mul_of_dvd_right eq (k.factorial:ℤ))).trans (dvd_of_eq (by ring))

theorem expand (k r a : ℕ) :
    (2:ℤ)^(a+a) ∣ (k.factorial:ℤ)*(Samples.slope k r (2^a):ℤ) -
      (2:ℤ)^a*(cleared k).derivative.eval (r:ℤ) := by
  have h := remainder (cleared k) (r:ℤ) ((r+2^a:ℕ):ℤ)
  rw [cleared_at,cleared_at] at h
  rw [Samples.slope,Nat.cast_sub (ways_mono_runs k r (r+2^a) (Nat.le_add_right _ _)),mul_sub,←two_mul, mul_comm 2 a, pow_mul]
  push_cast at h
  rwa [add_sub_cancel_left] at h

theorem critical_digit {k B y q : ℕ} (hk : 0 < k) (far : k.log2+B/2+q ≤ B) (safe : q ≤ k.log2+B/2)
    (fail : forest k B y = none) : ∃ r, Near k y q r := by
  obtain ⟨r,_,dv,all⟩ := filled hk fail
  have eq := (all 0).symm.of_dvd (Nat.pow_dvd_pow 2 (by omega : q ≤ B))
  rw [mul_zero,add_zero,Nat.modEq_iff_dvd] at eq
  push_cast at eq
  refine ⟨r,?_,?_⟩
  · rw [cleared_at,←mul_sub]
    exact dvd_mul_of_dvd_right eq _
  let a := k.log2+B/2
  have d : (2:ℤ)^(a+q) ∣ (Samples.slope k r (2^a):ℤ) := by
    exact_mod_cast (dvd_trans (Nat.pow_dvd_pow _ far) dv)
  have high := dvd_mul_of_dvd_right d (k.factorial:ℤ)
  have rem := expand k r a
  have lt : a+q ≤ a+a := by unfold a;omega
  have trans := dvd_sub high (dvd_trans (pow_dvd_pow _ lt) rem)
  rw [sub_sub_cancel,pow_add] at trans
  exact (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^a≠0)).mp trans

theorem open_critical {k : ℕ} {y : ℕ → ℕ} (hk : 0<k) (s : Stream y)
    (fail : ¬Fixed k y) : Critical k y := by
  intro q
  let B := 2*(k.log2+q+1)
  have pos : 0 < B := by unfold B;omega
  have no : forest k B (y B) = none := by
    cases e : forest k B (y B) with
    | none => rfl
    | some c => exact (fail (pass_fixed ⟨B,c,pos,e⟩)).elim
  obtain ⟨r,h⟩ := critical_digit hk (show k.log2+B/2+q ≤ B by unfold B;omega) (by unfold B;omega) no
  exact ⟨r,near_change h (s q B (by unfold B;omega)).symm⟩

end Window.Settling
