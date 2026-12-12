import clients.WalkOffset

/-! An imaginary argument cannot put both 2^s and 3^s on the real
axis unless it is zero. One of these two stretches detects every
real signed row, with a positive bound independent of the row. -/
noncomputable section
namespace CleanPeaches.WalkScale
open Complex

theorem phase {s : ℂ} (nz : s.im ≠ 0) {d : ℝ} (big : 1 < d)
    (real : ((d:ℂ)^s).im = 0) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ)*Real.pi = Real.log d * |s.im| := by
  have p := zero_lt_one.trans big
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr p.ne'),← ofReal_log p.le,exp_im,
    mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] at real
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp real).resolve_left
    (Real.exp_ne_zero _))
  have h := congrArg (fun x : ℝ ↦ |x|) hm
  simp only [abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (Real.log_pos big)] at h
  have same : (m.natAbs:ℝ) = |(m:ℝ)| := by
    rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs]
  refine ⟨m.natAbs,?_,by rw [same];exact h⟩
  apply Nat.pos_of_ne_zero
  intro eq
  rw [← same,eq,Nat.cast_zero,zero_mul] at h
  exact (mul_pos (Real.log_pos big) (abs_pos.mpr nz)).ne h

theorem separate {s : ℂ} (nz : s.im ≠ 0) :
    ((2:ℂ)^s).im ≠ 0 ∨ ((3:ℂ)^s).im ≠ 0 := by
  by_contra! both
  obtain ⟨m,mp,hm⟩ := phase (s:=s) nz (d:=2) (by norm_num) (by simpa using both.1)
  obtain ⟨n,np,hn⟩ := phase (s:=s) nz (d:=3) (by norm_num) (by simpa using both.2)
  have eq : (2:ℝ)^n = (3:ℝ)^m := by
    refine Real.log_injOn_pos (show 0 < (2:ℝ)^n by positivity)
      (show 0 < (3:ℝ)^m by positivity) ?_
    change Real.log ((2:ℝ)^n) = Real.log ((3:ℝ)^m)
    rw [Real.log_pow,Real.log_pow]
    apply mul_right_cancel₀ (abs_pos.mpr nz).ne'
    linear_combination -(n:ℝ)*hm + (m:ℝ)*hn
  have nt : (2:ℕ)^n = 3^m := by exact_mod_cast eq
  have cp := Nat.Coprime.pow n m (by decide : Nat.Coprime 2 3)
  rw [←nt,Nat.coprime_self] at cp
  exact (Nat.one_lt_pow np.ne' (show 1 < 2 by decide)).ne cp.symm

def gap (z : ℂ) := |z.im| / (1+‖z‖+|z.im|)

theorem gap_positive {z : ℂ} (h : z.im ≠ 0) : 0 < gap z :=
  div_pos (abs_pos.mpr h) (by positivity)

/-- A single nonreal stretch sees all choices of real coefficients. -/
theorem gap_le (z : ℂ) {x y : ℝ} (unit : |x|+|y| = 1) :
    gap z ≤ ‖(x:ℂ)+(y:ℂ)*z‖ := by
  let A := (x:ℂ)+(y:ℂ)*z
  have v : |y| * |z.im| ≤ ‖A‖ := by
    have h := abs_im_le_norm A
    simpa only [A,add_im,ofReal_im,mul_im,ofReal_re,zero_mul,zero_add,add_zero,abs_mul] using h
  have u : |x| ≤ ‖A‖+|y| * ‖z‖ := by
    have h := norm_sub_le A ((y:ℂ)*z)
    rw [show A-(y:ℂ)*z = x by unfold A;ring,norm_real,Real.norm_eq_abs,
      norm_mul,norm_real,Real.norm_eq_abs] at h
    exact h
  apply (div_le_iff₀ (by positivity : 0 < 1+‖z‖+|z.im|)).mpr
  change _ ≤ ‖A‖*_
  linarith only [mul_le_mul_of_nonneg_right u (abs_nonneg z.im),
    mul_le_mul_of_nonneg_right v (norm_nonneg z),v,congrArg (fun t ↦ t*|z.im|) unit]

theorem difference_pos {s : ℂ} (p : 0 < s.re) : 0 < ‖difference s‖ := by
  have h : ‖(2:ℂ)^s‖ = (2:ℝ)^s.re := by
    simpa using norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2) s
  apply norm_pos_iff.mpr
  intro z
  rw [sub_eq_zero.mp z,norm_one] at h
  exact (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) p).ne h

end CleanPeaches.WalkScale
