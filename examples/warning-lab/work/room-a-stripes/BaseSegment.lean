import PhaseValue

noncomputable section
namespace Stripes.Phase
open intervalIntegral

theorem fall_shift (k : ℕ) (z : ℂ) : fall (k+1) z = z * fall k (z-1) := by
  induction k with
  | zero => simp [fall,Window.Settling.falling]
  | succ k ih => rw [fall_succ,ih,fall_succ,Nat.cast_succ];ring

theorem fall_strip (n : ℕ) {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 0) :
    ‖fall n x‖ ≤ (n.factorial:ℝ) := by
  induction n with
  | zero => simp [fall,Window.Settling.falling]
  | succ n h =>
    rw [fall_succ,norm_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    apply mul_le_mul _ h (norm_nonneg _) (by positivity)
    rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩

theorem fall_segment (k : ℕ) {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ k) :
    ‖fall (k+1) x‖ ≤ (k.factorial:ℝ) := by
  induction k generalizing x with
  | zero =>
    have : x=0 := le_antisymm (by simpa using hi) lo
    simp [this,fall,Window.Settling.falling]
  | succ k ih =>
    rw [fall_shift,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,Complex.norm_of_nonneg lo]
    rcases le_total x 1 with h|h
    · exact (mul_le_of_le_one_left (norm_nonneg _) h).trans
        (fall_strip _ (by linarith) (by linarith))
    · have hz := ih (x:=x-1) (by linarith) (by rw [Nat.cast_succ] at hi;linarith)
      rw [Nat.factorial_succ,Nat.cast_mul]
      exact mul_le_mul hi hz (norm_nonneg _) (by positivity)

theorem real_G (k : ℕ) (x : ℝ) :
    G k x = ((∫ s in (0:ℝ)..L, envelope k x s : ℝ) : ℂ) := by
  have cont : Continuous (envelope k x) := by unfold envelope taper;fun_prop
  rw [G,← Complex.ofRealCLM_apply (∫ s in (0:ℝ)..L, envelope k x s),
    ← Complex.ofRealCLM.intervalIntegral_comp_comm (cont.intervalIntegrable 0 L)]
  simp only [Complex.ofRealCLM_apply,envelope,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_exp,kernel,wave]

theorem positive_G (k : ℕ) (x : ℝ) : ∃ u : ℝ, 0 ≤ u ∧ G k x = (u:ℂ) := by
  refine ⟨_,?_,real_G k x⟩
  exact intervalIntegral.integral_nonneg L_pos.le (fun s h =>
    mul_nonneg (pow_nonneg (taper_nonneg h.2) _) (Real.exp_pos _).le)

theorem small_G (k : ℕ) (x : ℝ) (lo : 0 ≤ x) : ‖G k x‖ < Real.exp (x*L) := by
  have bound (s : ℝ) (u : s ∈ Set.uIoc 0 L) : ‖kernel k x s‖ ≤ Real.exp (x*L) := by
    rw [Set.uIoc_of_le L_pos.le] at u
    rw [kernel,norm_mul,norm_pow,Complex.norm_of_nonneg (taper_nonneg u.2),norm_wave,
        Complex.ofReal_re]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le
      (pow_le_one₀ (taper_nonneg u.2) (taper_le u.1.le))).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left u.2 lo))
  have h := norm_integral_le_of_norm_le_const bound
  rw [sub_zero,abs_of_pos L_pos] at h
  exact h.trans_lt (mul_lt_of_lt_one_right (Real.exp_pos _) L_lt)

theorem positive_fall (k : ℕ) (x : ℝ) (high : k ≤ x) :
    ∃ u : ℝ, 0 ≤ u ∧ fall (k+1) x = (u:ℂ) := by
  induction k with
  | zero =>
    exact ⟨x,by simpa using high,by simp [fall,Window.Settling.falling]⟩
  | succ k ih =>
    rw [Nat.cast_succ] at high
    obtain ⟨u,pos,h⟩ := ih (by linarith)
    refine ⟨(x-(k+1))*u,mul_nonneg (by linarith) pos,?_⟩
    rw [fall_succ,Nat.cast_succ,h]
    push_cast
    rfl

theorem positive_F (k : ℕ) (x : ℝ) (high : k ≤ x) :
    ∃ u : ℝ, 0 < u ∧ F k x = (u:ℂ) := by
  induction k with
  | zero => exact ⟨1,by norm_num,by simp [F,Window.Settling.cleared]⟩
  | succ k ih =>
    rw [Nat.cast_succ] at high
    obtain ⟨u,pos,h⟩ := ih (by linarith)
    obtain ⟨v,low,l⟩ := positive_fall k x (by linarith)
    refine ⟨(k+1)*u+v,by positivity,?_⟩
    rw [F_succ,h,l]
    push_cast
    rfl

theorem real_segment (k : ℕ) (x : ℝ) (lo : 0 ≤ x) : excess k x < 0 := by
  rw [excess,sub_neg,goal_norm,Complex.ofReal_re]
  rcases le_total x (k:ℝ) with low|high
  · rw [norm_mul]
    have pos : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    exact (mul_le_mul_of_nonneg_right (fall_segment k lo low) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (small_G k x lo) pos)
  · obtain ⟨u,pos,h⟩ := positive_F k x high
    obtain ⟨v,v0,hv⟩ := positive_fall k x high
    obtain ⟨w,w0,hw⟩ := positive_G k x
    have e := remainder_identity k (x:ℂ)
    rw [h,hv,hw,wave,← Complex.ofReal_mul x L,← Complex.ofReal_exp] at e
    have eq : v*w = (k.factorial:ℝ)*Real.exp (x*L)-u := by exact_mod_cast e
    rw [hv,hw,norm_mul,Complex.norm_of_nonneg v0,Complex.norm_of_nonneg w0,eq]
    linarith

end Stripes.Phase
