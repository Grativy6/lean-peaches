import EarlyDigits
import RemoveBoth

noncomputable section
namespace Stripes.Expansion
open Slide Stride Phase
open Window.Roots (places)

variable {a b m p R H J g t : ℕ}

theorem admissible (p : ℕ) (large : 5 ≤ p) :
    4*(p+3) ≤ 2^p := by
  induction p,large using Nat.le_induction with
  | base => decide
  | succ i _ ih => rw [pow_succ];omega

theorem covers (late : 28 ≤ m) :
    4 ≤ m.log2 ∧ 4*(m.log2+3) ≤ m := by
  have pos : m≠0 := by omega
  have low := (Nat.le_log2 pos).mpr (by omega : 2^4 ≤ m)
  refine ⟨low,?_⟩
  by_cases first : m.log2=4
  · omega
  exact (admissible _ (by omega)).trans (Nat.log2_self_le pos)

theorem room (late : 28 ≤ m) (small : b ≤ 1)
    (fit : t ≤ 2^(m-m.log2)) :
    (places (row b m t)).card=row b m t := by
  let k := row b m t
  let p := m.log2
  let g := p+3
  let R := 2*m-p+1
  let H := 2*m
  let J := H+R
  have pos : 4 ≤ p := (covers late).1
  have deep : 4*g ≤ m := (covers late).2
  have low : p ≤ m := by unfold g at deep;omega
  have high : m < 2^(p+1) := Nat.lt_log2_self
  have upper : 4*m < 2^g := by
    rw [show g=2+(p+1) by unfold g;omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_left high (by decide : 0 < 4)
  have base : b < 2^m := lt_of_le_of_lt (by omega : b ≤ m) Nat.lt_two_pow_self
  have cap : row b m t-b ≤ 2^(2*m-p) := by
    rw [row,Nat.add_sub_cancel_left,show 2*m-p=m+(m-p) by omega,pow_add]
    exact Nat.mul_le_mul_left _ fit
  have top : k < 2^R := by
    have pow : 2 ≤ 2^(2*m-p) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 2*m-p)
    unfold R k
    rw [pow_succ]
    omega
  have limit : J+1 < 2^g := by unfold J H R;omega
  have start : b ≤ J := by unfold J H;omega
  have same : deficit k=deficit b := by
    by_contra failed
    have rem : k%2^m=b := by rw [show k=b+2^m*t from rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt base]
    obtain ⟨x,i,big,old,seed⟩ := later_seed small rem
      (by omega : 2*(g+3) < m) (by omega) (by rw [small_horizon small];omega)
      (by omega : 2+(g+1) ≤ g+3) failed
    rw [pow_succ] at big
    have lo : J < x := by omega
    have inside := (Frequency.seed_small seed).1
    have bound := (Nat.log_mono_right top.le).trans (Nat.log_pow (by decide) R).le
    have close := (Nat.log_mono_right inside).trans bound
    have read : Reading b m R J H x t := by
      have initial := Seeds.seed_precision (by omega) seed
      refine ⟨lo,inside,top,Slide.truncate lo inside bound (by unfold J;omega) ?_⟩
      have : 2*(H+R) < 2^g*2 := by unfold J at limit;omega
      exact initial.of_le (by omega)
    have safe := outside small start limit (by omega) (show p+3=g from rfl) deep high cap
      (by unfold H;omega) read
    exact away small start limit deep (by omega) (by unfold H;omega)
      (by unfold R H;omega) (by unfold J;omega) safe read
  have full := (Mass.small_original small).1
  unfold deficit at same
  have := Density.root_cap k
  change (places k).card=k
  omega

/-- The bound is inclusive. The power of two held back is the
    largest power of two not exceeding the number of appended zeros. -/
theorem twins (late : 28 ≤ m) (fit : t ≤ 2^(m-m.log2)) :
    (places (2^m*t)).card=2^m*t ∧ (places (2^m*t+1)).card=2^m*t+1 :=
  ⟨by simpa [row] using room late (by decide : 0 ≤ 1) fit,
    by simpa [row,add_comm] using room late (by decide : 1 ≤ 1) fit⟩

end Stripes.Expansion
