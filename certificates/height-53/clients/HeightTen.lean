import clients.AbelCounter

/-! Nine residue labels with vanishing average error. Each quadratic
remainder supplies a bounded primitive. All signs and endpoint weights
are checked against the actual row before evaluating the integer counter. -/
namespace CleanPeaches.HeightTen
open Finset AbelCounter SignedAbel

def tooth (d n : ℕ) := ((n+1)%d) * (d-((n+1)%d))

theorem tooth_le (d n : ℕ) : 4 * tooth d n ≤ d^2 := by
  unfold tooth
  by_cases zero : d = 0
  · simp [zero]
  have h := Nat.mod_lt (n+1) (Nat.pos_of_ne_zero zero)
  let r := (n+1)%d
  have eq : r+(d-r) = d := Nat.add_sub_of_le h.le
  change 4*(r*(d-r)) ≤ d^2
  have sq : 4*(r*(d-r)) ≤ (r+(d-r))^2 := by
    nlinarith only [sq_nonneg ((r:ℤ)-((d-r:ℕ):ℤ))]
  rwa [eq] at sq

theorem difference {d : ℕ} (pos : 0 < d) (n : ℕ) :
    (tooth d (n+1) : ℚ) - tooth d n = (d:ℚ)-1-2*((n+1)%d:ℕ) := by
  let r := (n+1)%d
  have le : r < d := Nat.mod_lt _ pos
  unfold tooth
  rw [← Nat.mod_add_mod (n+1) d 1]
  change (((r+1)%d * (d - (r+1)%d):ℕ):ℚ) - ↑(r*(d-r)) = (d:ℚ)-1-2*r
  rcases (show r+1 ≤ d from le).eq_or_lt with eq|lt
  · rw [eq,Nat.mod_self,Nat.zero_mul,Nat.cast_zero,Nat.cast_mul,Nat.cast_sub le.le]
    have cast : (r:ℚ)+1 = d := by exact_mod_cast eq
    rw [← cast]
    ring
  · rw [Nat.mod_eq_of_lt lt,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub le.le,Nat.cast_sub lt.le,
      Nat.cast_add_one]
    ring

def positive (n : ℕ) :=
  315*tooth 2 n + 210*tooth 3 n + 126*tooth 5 n +
    90*tooth 7 n + 39*tooth 11 n + 2*tooth 12 n

def negative (n : ℕ) :=
  1260 + 105*tooth 6 n + 17*tooth 9 n + 30*tooth 10 n

def cumulative := primitive positive negative 1260

def labels : Finset ℕ := {2,3,5,6,7,9,10,11,12}

def coeff : ℕ → ℚ
  | 2 | 3 | 5 | 7 => 1
  | 6 => -1
  | 9 => -306/1260
  | 10 => -600/1260
  | 11 => 858/1260
  | 12 => 48/1260
  | _ => 0

def row : ResidueRow where
  support := labels
  positive d hd := by simp [labels] at hd;omega
  weight d := coeff d.val

theorem cap (k : ℕ) : |(cumulative k:ℝ)| ≤ 3 := by
  have p : positive k ≤ 3930 := by
    unfold positive
    linarith only [tooth_le 2 k,tooth_le 3 k,tooth_le 5 k,tooth_le 7 k,tooth_le 11 k,tooth_le 12 k]
  have neg : negative k ≤ 3300 := by
    unfold negative
    linarith only [tooth_le 6 k,tooth_le 9 k,tooth_le 10 k]
  have low : 1260 ≤ negative k := by unfold negative; omega
  have h : FiniteRadius.gap (positive k) (negative k) ≤ 3*1260 := by
    unfold FiniteRadius.gap
    omega
  rw [cumulative,primitive_abs,div_le_iff₀ (by positivity)]
  exact_mod_cast h

set_option maxHeartbeats 800000 in
theorem fits_primitive : Prefix row cumulative := by
  refine ⟨by decide +kernel,fun k ↦ ?_⟩
  let entry (d : ℕ) := coeff d * ((((k+1)%d:ℕ):ℚ)/d)
  change _ = 1 - ∑ d : ↥labels, entry d.val
  rw [sum_coe_sort]
  norm_num [labels,entry,coeff,cumulative,primitive,positive,negative]
  have h (d : ℕ) (p : 0 < d) := difference p k
  linear_combination
    (315*h 2 (by decide) + 210*h 3 (by decide) + 126*h 5 (by decide) -
      105*h 6 (by decide) + 90*h 7 (by decide) - 17*h 9 (by decide) -
      30*h 10 (by decide) + 39*h 11 (by decide) + 2*h 12 (by decide)) / 1260

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem counted : AbelCounter.count positive negative 1260 10000000000 1024 = 96164299 := by
  decide +kernel

attribute [local irreducible] CleanPeaches.SignedAbel.bill

private theorem margin {x : ℝ} (h : x ≤ ((96164299:ℕ):ℝ) / ↑(10000000000:ℕ)) :
    x + (3/32)/(((1024:ℕ):ℝ)+1) < 1/103 := by
  norm_num at h ⊢
  linarith only [h]

theorem cost : bill cumulative 1024 + (3/32)/(((1024:ℕ):ℝ)+1) < 1/103 := by
  exact margin (AbelCounter.upper (by decide) (by decide) counted.le)

private theorem impossible {x y : ℝ} (nn : 0 ≤ x) (le : x ≤ 103) (low : y < 1/103)
    (need : 1 ≤ x*y) : False := by
  have xp := pos_of_mul_pos_left (zero_lt_one.trans_le need) (by
    exact (pos_of_mul_pos_right (zero_lt_one.trans_le need) nn).le)
  linarith only [need,le,mul_lt_mul_of_pos_left low xp]

/-- A single bounded cumulative error excludes a whole lemniscate, with
no singularity at Re(s)=1/2. -/
theorem region {s : ℂ} (right : 1/2 ≤ s.re) (off : s ≠ 1)
    (inside : ‖s‖ * ‖s+1‖ ≤ 103) : riemannZeta s ≠ 0 := by
  intro zero
  have need := SignedAbel.obstruction fits_primitive cap
    (by norm_num : (0:ℝ)<32) (by norm_num : (32:ℝ)^2 ≤ ((1024:ℕ):ℝ)) right off zero
  exact impossible (by positivity) inside cost need

open Complex

theorem right_half {s : ℂ} (right : 1/2 ≤ s.re) (off : s ≠ 1) (low : |s.im| ≤ 10) :
    riemannZeta s ≠ 0 := by
  rcases lt_or_ge 1 s.re with high|small
  · exact riemannZeta_ne_zero_of_one_lt_re high
  have im2 := sq_le_sq' (abs_le.mp low).1 (abs_le.mp low).2
  have first : ‖s‖^2 ≤ 101 := by
    rw [Complex.sq_norm,normSq_apply]
    nlinarith only [im2,sq_le_sq' (show -1 ≤ s.re by linarith) small]
  have next : ‖s+1‖^2 ≤ 104 := by
    rw [Complex.sq_norm,normSq_apply,add_re,add_im,one_re,one_im]
    nlinarith only [im2,sq_le_sq' (show -2 ≤ s.re+1 by linarith) (show s.re+1 ≤ 2 by linarith)]
  apply region right off
  apply (sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 103)).mp
  rw [mul_pow]
  exact (mul_le_mul first next (sq_nonneg _) (by norm_num)).trans (by norm_num)

/-- The same exclusions as in Mathlib's statement. The conclusion
covers the critical line itself and both sides through height ten. -/
theorem above_ten (s : ℂ) (zero : riemannZeta s = 0)
    (nontrivial : ¬ ∃ n : ℕ, s = -2 * ((n:ℂ)+1)) (off : s ≠ 1) :
    10 < |s.im| := by
  by_contra! low
  rcases le_or_gt (1/2) s.re with right|left
  · exact right_half right off low zero
  have nz : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at zero
    norm_num at zero
  have gamma : s.Gammaℝ ≠ 0 := by
    intro h
    obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    cases n with
    | zero => exact nz (by simpa using hn)
    | succ n =>
      apply nontrivial ⟨n,?_⟩
      push_cast at hn
      linear_combination hn
  have completed : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero nz,div_eq_zero_iff] at zero
    exact zero.resolve_right gamma
  have reflect : 1/2 ≤ (1-s).re := by rw [sub_re,one_re]; linarith
  have ht : |(1-s).im| ≤ 10 := by simpa using low
  have notPole : (1-s : ℂ) ≠ 1 := by
    intro h
    apply nz
    linear_combination -h
  apply right_half reflect notPole ht
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr off.symm), completedRiemannZeta_one_sub,
    completed, zero_div]

end CleanPeaches.HeightTen
