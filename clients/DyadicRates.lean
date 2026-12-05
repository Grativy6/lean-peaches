import clients.PaidWindow

/-! Across an entire chain of consecutive doublings, bounded midpoint errors
at any positive power imply the same power for the endpoint errors. -/
namespace CleanPeaches.DyadicRates
open MeasureTheory ResidueRow MovingPair PaidWindow

private noncomputable def residual (r : ResidueRow) : CellSpace := cellConstant-r.vector

private theorem twice_midpoint (r s : ResidueRow) :
    residual (midpoint r s) + residual (midpoint r s) = residual r + residual s := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (residual (midpoint r s)) (residual (midpoint r s)),
    Lp.coeFn_add (residual r) (residual s), (midpoint r s).residual_ae,
    r.residual_ae,s.residual_ae] with x h1 h2 hm hr hs
  rw [h1,h2]
  simp only [Pi.add_apply,residual,hm,hr,hs,midpoint_reading,Rat.cast_div,Rat.cast_add,
    Rat.cast_ofNat]
  ring

private theorem lengths (r s : ResidueRow) :
    2 * ‖residual (midpoint r s)‖ ≤ ‖residual r‖ + ‖residual s‖ ∧
    ‖residual s‖ ≤ 2 * ‖residual (midpoint r s)‖ + ‖residual r‖ := by
  let v := residual (midpoint r s)
  have eq : v+v = residual r+residual s := twice_midpoint r s
  have scale : ‖v+v‖ = 2*‖v‖ := by rw [←two_smul ℝ v,norm_smul]; norm_num
  have split : residual s = (v+v)-residual r := by rw [eq]; abel
  exact ⟨scale.symm.trans_le (eq ▸ norm_add_le _ _),
    calc ‖residual s‖ = ‖(v+v)-residual r‖ := congrArg norm split
         _ ≤ _ := (norm_sub_le _ _).trans_eq (by rw [scale])⟩

private def NormRate (r : ℕ → ResidueRow) (R : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖residual (r j)‖ ≤ C*R^j

private theorem sequence_rate (r : ℕ → ResidueRow) {R : ℝ} (large : 1 < R) :
    NormRate r R ↔ NormRate (fun j ↦ midpoint (r j) (r (j+1))) R := by
  have rp : 0 ≤ R := (zero_lt_one.trans large).le
  constructor
  · rintro ⟨C,nonneg,bound⟩
    refine ⟨(C+C*R)/2, by positivity, fun j ↦ ?_⟩
    have b := bound (j+1)
    rw [pow_succ] at b
    linarith only [(lengths (r j) (r (j+1))).1,bound j,b]
  · rintro ⟨C,nonneg,bound⟩
    let D := max ‖residual (r 0)‖ (2*C/(R-1))
    have initial : ‖residual (r 0)‖ ≤ D := le_max_left _ _
    have geometric : 2*C ≤ D*(R-1) :=
      (div_le_iff₀ (sub_pos.mpr large)).mp (le_max_right _ _)
    refine ⟨D,(norm_nonneg _).trans initial,fun j ↦ ?_⟩
    induction j with
    | zero => simpa using initial
    | succ j ih =>
      have enough : D+2*C ≤ D*R := by linarith only [geometric]
      have step := (lengths (r j) (r (j+1))).2
      have b := bound j
      change ‖residual (midpoint (r j) (r (j+1)))‖ ≤ _ at b
      rw [pow_succ]
      linarith only [step,ih,b,mul_le_mul_of_nonneg_right enough (pow_nonneg rp j)]

/-- The multiplicative constant is free. At R equal to the fourth root of two,
this is a square-root cutoff bound for bills on a doubling sequence. -/
def BillRate (r : ℕ → ResidueRow) (cutoff : ℕ → ℕ) (R : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ((r j).bill (cutoff j) : ℝ) ≤ C*(R^j)^2

private theorem bill_rate (r : ℕ → ResidueRow) (cutoff : ℕ → ℕ) {R : ℝ} (large : 1 ≤ R) :
    BillRate r cutoff R ↔ NormRate r R := by
  have rp : 0 ≤ R := zero_le_one.trans large
  constructor
  · rintro ⟨C,nonneg,bound⟩
    refine ⟨Real.sqrt (C+1),Real.sqrt_nonneg _,fun j ↦ ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg rp j))).mp
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ C+1 by linarith)]
    have padding : 1 ≤ (R^j)^2 := one_le_pow₀ (one_le_pow₀ large)
    have paid := ((r j).bill_encloses (cutoff j)).2
    change ‖residual (r j)‖^2 ≤ _ at paid
    linarith only [paid,bound j,padding]
  · rintro ⟨C,nonneg,bound⟩
    refine ⟨C^2,sq_nonneg _,fun j ↦ ?_⟩
    have upper := pow_le_pow_left₀ (norm_nonneg _) (bound j) 2
    rw [mul_pow] at upper
    exact ((r j).bill_encloses (cutoff j)).1.trans upper

/-- On all doublings of any starting cutoff the endpoint and midpoint bills
have precisely the same positive polynomial growth classes, up to constants.
The statement does not assume the estimates at any of those cutoffs. -/
theorem doubling_classes (h : ℕ) {R : ℝ} (large : 1 < R) :
    BillRate (fun j ↦ base (2^j*h)) (fun j ↦ 2^j*h) R ↔
    BillRate (fun j ↦ dyadic (2^j*h)) (fun j ↦ 2^j*h) R := by
  let r (j : ℕ) := base (2^j*h)
  have link (j : ℕ) : midpoint (r j) (r (j+1)) = dyadic (2^j*h) := by
    dsimp [r,dyadic]
    rw [show (2:ℕ)^(j+1)*h = 2*(2^j*h) by ring]
  rw [bill_rate _ _ large.le, bill_rate _ _ large.le]
  simpa only [link] using sequence_rate r large

end CleanPeaches.DyadicRates
