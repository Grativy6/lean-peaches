import clients.WalkScale

/-! The leading term of the scaled measurement at a zero. The error
bound is independent of the cutoff N. -/
noncomputable section
namespace CleanPeaches.WalkScale
open Smoothed Pulse Complex Finset MeasureTheory MertensEnvelope

def walk (n : ℕ) := (mertens n:ℝ)

def mass (f : ℕ → ℝ) (N : ℕ) := (∑ i ∈ range N, |f i|)/(N:ℝ)

def bias (s : ℂ) := ‖s+1‖ + 3*‖s‖

theorem zero : walk 0 = 0 := by simp [walk,mertens]

theorem key_small {s : ℂ} (p : 0 < s.re) (small : s.re ≤ 1) {N i : ℕ}
    (np : 0 < N) (ip : 0 < i) :
    ‖key s N i - key s N (i+1)‖ ≤ (1+‖s‖)/N := by
  have pos : 0 < (N:ℝ) := by positivity
  rw [key_eq np,key_eq np,← mul_sub,norm_mul,Nat.cast_add_one,
    ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos pos]
  apply (mul_le_mul_of_nonneg_left
    (flat_difference p small (by positivity : 0 < (i:ℝ)) (by positivity : 0 < (1:ℝ)/N))
    (by positivity : 0 ≤ (N:ℝ)^s.re)).trans_eq
  rw [one_div,Real.inv_rpow pos.le]
  field_simp

theorem bound {s : ℂ} (p : 0 < s.re) (small : s.re ≤ 1) {N : ℕ}
    (np : 0 < N) {f : ℕ → ℝ} (z : f 0 = 0) :
    ‖value s N f‖ ≤ (1+‖s‖)*mass f N := by
  unfold value mass
  rw [←mul_div_assoc,mul_sum,Finset.sum_div]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i _
  by_cases eq : i = 0
  · simp [eq,z]
  rw [norm_mul,norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (key_small p small np (Nat.pos_of_ne_zero eq))
    (abs_nonneg _)).trans_eq (by ring)

theorem endpoint {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (hz : riemannZeta s = 0)
    {N j : ℕ} (np : 0 < N) (late : N ≤ j) : key s N j = 0 := by
  exact zero_moment p off hz ((le_div_iff₀ (by positivity : 0 < (N:ℝ))).mpr (by
    rw [one_mul];exact_mod_cast late))

theorem matched {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (hz : riemannZeta s = 0)
    {N : ℕ} (large : 2 ≤ N) :
    value s N walk = -(N:ℂ)^s * (∫ x in (1/(N:ℝ))..1, blend s N x) := by
  have pos : 0 < N := by omega
  let F (j : ℕ) := (walk j:ℂ) * (key s N j - key s N (j+1))
  have eq : value s N walk = ∑ d ∈ Ioc 0 N, F d := by
    have a : F N = 0 := by simp [F,endpoint p off hz pos le_rfl,endpoint p off hz pos (Nat.le_succ N)]
    have b : F 0 = 0 := by simp [F,zero]
    have lab : range (N+1) = Icc 0 N := by ext; simp
    have all := sum_range_succ F N
    rw [lab,Icc_eq_cons_Ioc (Nat.zero_le _),sum_cons,b,a,zero_add,add_zero] at all
    exact all.symm
  rw [eq,remaining p off hz large,neg_mul_neg,mul_sum]
  apply sum_congr rfl
  intro d _
  unfold F walk
  rw [key_eq pos,key_eq pos,←mul_sub,ofReal_ratCast]
  ring

theorem measure {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) (hz : riemannZeta s = 0)
    {N : ℕ} (large : 2 ≤ N) :
    ‖(N:ℂ)^s*mainTerm s + s*(s+1)*value s N walk‖ ≤ bias s := by
  let u := 1/(N:ℝ)
  have pos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have up : 0 < u := by dsimp [u];positivity
  have le : u ≤ 1 := by
    rw [show u = 1/(N:ℝ) from rfl,div_le_one pos]
    exact_mod_cast (by omega : 1 ≤ N)
  have inv : (N:ℂ)^s * (u:ℂ)^s = 1 := by
    rw [← ofReal_natCast,← ofReal_mul_cpow pos.le,← ofReal_mul]
    have eq : (N:ℝ)*u = 1 := by dsimp [u];field_simp
    rw [eq,ofReal_one,one_cpow]
  have id : (N:ℂ)^s*mainTerm s + s*(s+1)*value s N walk =
      -(s+1-3*(u:ℂ)*s) := by
    rw [matched p off hz large]
    have e := evaluation p large
    dsimp only at e
    unfold u at *
    linear_combination -(N:ℂ)^s * e - (s+1-3*((1/(N:ℝ):ℝ):ℂ)*s)*inv
  rw [id,norm_neg]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg up.le,bias]
  linarith only [mul_le_mul_of_nonneg_right le (norm_nonneg s)]

end CleanPeaches.WalkScale
