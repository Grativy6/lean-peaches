import PhaseEdges

noncomputable section
namespace Stripes.Phase
open Real unitInterval

def point (k : ℕ) (δ ε R : ℝ) (p : Box) : ℂ :=
  (((2*(k:ℝ)*p.1 - (1-p.1.val)*(δ+R*p.2)):ℝ):ℂ) +
    ((ε+R*p.1.val*p.2.val:ℝ):ℂ)*Complex.I

theorem point_re (k : ℕ) (δ ε R : ℝ) (p : Box) :
    (point k δ ε R p).re = 2*k*p.1.val-(1-p.1.val)*(δ+R*p.2.val) := by simp [point]
theorem point_im (k : ℕ) (δ ε R : ℝ) (p : Box) :
    (point k δ ε R p).im = ε+R*p.1.val*p.2.val := by simp [point]

/-- Every indicated phase yields a complex root with positive
    imaginary part. The phase itself keeps different roots separate. -/
theorem phase_root (k j : ℕ) (lo : 1 ≤ j) (hi : 2*j ≤ k) :
    ∃ z : ℂ, 0 < z.im ∧ F k z = 0 ∧ phase k z = 2*π*j := by
  have hk : 0 < k := by omega
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨δ,hd,small⟩ := strip k
  obtain ⟨ε,he,ed,tiny⟩ := thin k hd
  obtain ⟨B,hB,large⟩ := far hk
  let R := 2*(B+(k:ℝ))
  have hr : 0 < R := by unfold R;positivity
  let z := point k δ ε R
  have cont : Continuous z := by unfold z point;fun_prop
  have bound (p : Box) : (z p).re ≤ 2*k := by
    rw [show z=point k δ ε R from rfl,point_re]
    have h := mul_nonneg (sub_nonneg.mpr p.1.property.2)
      (add_nonneg hd.le (mul_nonneg hr.le p.2.property.1))
    exact (sub_le_self _ h).trans (mul_le_of_le_one_right (by positivity) p.1.property.2)
  have upper (p : Box) : 0 < (z p).im := by
    rw [show z=point k δ ε R from rfl,point_im]
    exact add_pos_of_pos_of_nonneg he
      (mul_nonneg (mul_nonneg hr.le p.1.property.1) p.2.property.1)
  have bottom (u : I) : excess k (z (u,0)) < 0 := by
    apply small _ _ (bound _) (upper _).le
    · simp [z,point_im,ed]
    · simp only [z,point_re,show (0:I).val=0 from rfl,mul_zero,add_zero]
      nlinarith [mul_nonneg kp.le u.property.1,mul_nonneg hd.le u.property.1]
  have top (u : I) : 0 < excess k (z (u,1)) := by
    apply large _ (bound _)
    rcases le_total (u:ℝ) (1/2) with h|h
    · apply le_trans _ (Complex.abs_re_le_norm _)
      apply le_trans _ (neg_le_abs _)
      simp only [z,point_re,show (1:I).val=1 from rfl,mul_one]
      have le := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(k:ℝ) by positivity)
      have rr := mul_le_mul_of_nonneg_right h (add_nonneg hd.le hr.le)
      unfold R at *
      linarith
    · apply le_trans _ (Complex.abs_im_le_norm _)
      apply le_trans _ (le_abs_self _)
      simp only [z,point_im,show (1:I).val=1 from rfl,mul_one]
      have le := mul_le_mul_of_nonneg_left h hr.le
      unfold R at *
      linarith
  have left (v : I) : 0 < phase k (z (0,v)) - 2*π*j := by
    have low : (z (0,v)).re ≤ -δ := by
      simp only [z,point_re,show (0:I).val=0 from rfl,mul_zero,sub_zero,one_mul]
      linarith [mul_nonneg hr.le v.property.1]
    have limit := left_angle hk hd low (upper _) (by simpa [z,point_im] using tiny)
    have le := mul_le_mul_of_nonneg_right (by exact_mod_cast hi : 2*(j:ℝ) ≤ k) Real.pi_pos.le
    linarith
  have right (v : I) : phase k (z (1,v)) - 2*π*j < 0 := by
    have edge : (z (1,v)).re = 2*k := by simp [z,point_re]
    have limit := right_angle hk edge (upper _)
    have le := mul_le_mul_of_nonneg_left (by exact_mod_cast lo : 1 ≤ (j:ℝ))
      (show 0 ≤ 2*π by positivity)
    linarith
  obtain ⟨p,low,high⟩ := crossing (fun p => excess k (z p))
    (fun p => phase k (z p)-2*π*j) ((excess_cont k).comp cont)
    ((phase_cont hk cont bound upper).sub continuous_const) bottom top left right
  exact ⟨z p,upper p,target_root low (sub_eq_zero.mp high),sub_eq_zero.mp high⟩

end Stripes.Phase
