import clients.ListPrice

/-! A sufficient test with rational hypotheses only. The inputs are
nonnegative integers and two finite lists. The same checker can be used
at a different height without repeating the analysis. -/
namespace CleanPeaches.HeightCertificate
open Complex ListRow MovingScale HeightClient

def lower (a j : ℕ) : ℚ :=
  2 * (j * (693/1000:ℚ) + 1 - (2:ℚ)^j / a) - 1/4

theorem log_bound {a : ℕ} (p : 0 < a) (j : ℕ) :
    (lower a j : ℝ) ≤ 2 * Real.log a - 1/4 := by
  have x : (0:ℝ) < a := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (a:ℝ)/2^j)
  rw [inv_div,Real.log_div x.ne' (by positivity),Real.log_pow] at h
  have l := mul_le_mul_of_nonneg_left
    (show (693:ℝ)/1000 ≤ Real.log 2 by linarith only [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) j)
  unfold lower
  push_cast
  linarith only [h,l]

structure Input where
  row : Data
  a : ℕ
  j : ℕ
  scale : ℕ
  stop : ℕ
  units : ℕ
  height : ℕ
  deriving Repr

def Valid (i : Input) : Prop :=
  i.row.ready ∧ 0 < i.a ∧ 0 < i.scale ∧ i.a^2 ≤ i.stop ∧
  i.row.tally i.a i.scale i.stop ≤ i.units ∧
  ((i.height:ℚ)^2+4)*i.row.priceQ i.a i.scale i.stop i.units < lower i.a i.j

instance (i : Input) : Decidable (Valid i) := by unfold Valid;infer_instance

theorem product {s : ℂ} {T : ℝ} (lo : 1/2 < s.re) (hi : s.re < 1) (h : |s.im| ≤ T) :
    ‖s*(s+1)‖ ≤ T^2 + 4 := by
  have im2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have a : ‖s‖^2 ≤ T^2 + 4 := by
    rw [Complex.sq_norm,normSq_apply]
    linarith only [im2,sq_le_sq' (show -1 ≤ s.re by linarith) hi.le]
  have b : ‖s+1‖^2 ≤ T^2 + 4 := by
    rw [Complex.sq_norm,normSq_apply,add_re,add_im,one_re,one_im]
    linarith only [im2,sq_le_sq' (show -2 ≤ s.re+1 by linarith) (show s.re+1 ≤ 2 by linarith)]
  rw [norm_mul]
  linarith only [a,b,sq_nonneg (‖s‖ - ‖s+1‖)]

theorem right {i : Input} (h : Valid i) {s : ℂ}
    (high : 1/2 < s.re) (height : |s.im| ≤ i.height) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with big|small
  · exact riemannZeta_ne_zero_of_one_le_re big
  obtain ⟨ready,ap,sp,stop,units,cost⟩ := h
  obtain ⟨t,atA,price⟩ := Data.trial ready ap sp stop units
  apply t.right high
  rw [atA]
  have cap := mul_le_mul (product high small height) price t.cost_nonneg (by positivity)
  have pay := (Rat.cast_lt (K:=ℝ)).mpr cost
  push_cast at pay
  exact cap.trans_lt (pay.trans_le (log_bound ap i.j))

theorem upTo_of_right {T : ℝ} (exclude : ∀ {s : ℂ}, 1/2 < s.re → |s.im| ≤ T →
    riemannZeta s ≠ 0) : UpTo T := by
  intro s zero nontrivial off height
  rcases lt_trichotomy s.re (1/2) with left|eq|high
  · exfalso
    have nz : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at zero
      norm_num at zero
    have gamma : s.Gammaℝ ≠ 0 := by
      intro g
      obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp g
      cases n with
      | zero => exact nz (by simpa using hn)
      | succ n =>
        apply nontrivial ⟨n,?_⟩
        push_cast at hn
        linear_combination hn
    have completed : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero nz,div_eq_zero_iff] at zero
      exact zero.resolve_right gamma
    have reflect : 1/2 < (1-s).re := by rw [sub_re,one_re];linarith
    have low : |(1-s).im| ≤ T := by simpa using height
    apply exclude reflect low
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr off.symm), completedRiemannZeta_one_sub,
      completed,zero_div]
  · exact eq
  · exact (exclude high height zero).elim

/-- Soundness gives the stock conclusion with the input height bound. -/
theorem sound {i : Input} (h : Valid i) : UpTo i.height :=
  upTo_of_right fun high small ↦ right h high small

theorem rh_of_certificates (h : ∀ K : ℕ, ∃ i : Input, K ≤ i.height ∧ Valid i) :
    _root_.RiemannHypothesis := by
  apply all_heights_iff.mp
  intro K
  obtain ⟨i,late,ok⟩ := h K
  exact ⟨i.height,by exact_mod_cast late,sound ok⟩

end CleanPeaches.HeightCertificate
