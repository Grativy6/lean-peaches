import DoubleMarks

/-! Two independent changes to the energy moments, invisible to every
listed velocity measurement and preserving the slope at the old peak. -/
noncomputable section
namespace RingLab.Mixture
open Real Set

structure Silent (S : Finset ℝ) (F : Flow) : Prop where
  flow : Realized F
  hidden : ∀ q ∈ S, F 3 q = 0
  flat : HasDerivAt (F 3) 0 4

theorem controls (S : Finset ℝ) (h4 : (4:ℝ)∈S) :
    (∃ P, Silent S P ∧ 0<overlap P 0 ∧ 0<overlap P 3) ∧
    (∃ H, Silent S H ∧ 0<overlap H 0 ∧ overlap H 3<0) := by
  let L : ℝ := 8*(2*S.card+2:ℝ)
  have pos : 0<L := by unfold L; positivity
  obtain ⟨a,b⟩ := pair_controls S (L:=L)
    (by unfold L; linarith [Nat.cast_nonneg (α:=ℝ) S.card])
  obtain ⟨P,hp,ep⟩ := lift_slice a
  obtain ⟨Q,hq,eq⟩ := lift_slice b
  have nonneg (q : ℝ) : 0 ≤ P 3 q := by
    rw [ep,pad,mark]
    positivity
  have clear (q : ℝ) (miss : q∉S) : 0 < P 3 q := by
    rw [ep];exact pad_clear S pos q miss
  have p0 (q : ℝ) (hs : q∈S) : P 3 q=0 := by
    rw [ep];exact (pad_jet S L q hs).1
  have pd : HasDerivAt (P 3) 0 4 := by rw [ep]; exact (pad_jet S L 4 h4).2
  have both := signs S hp 1 (fun q _ => ⟨nonneg q,clear q⟩)
    (fun q _ => by rw [one_mul];exact ⟨nonneg q,clear q⟩)
  let H := Q+(-1:ℝ) • P
  have hh : Realized H := plus hq (times (-1) hp)
  have form : H 3 = fun q => (mark L q-1)*P 3 q := by
    funext q
    simp only [H,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq,ep]
    ring
  have h0 (q : ℝ) (hs : q∈S) : H 3 q=0 := by rw [form]; simp [p0 q hs]
  have hd : HasDerivAt (H 3) 0 4 := by
    have e := ((mark_deriv L 4).sub_const 1).fun_mul pd
    rw [p0 4 h4,mul_zero,mul_zero,add_zero] at e
    rw [form];exact e
  have up (q : ℝ) (n : q<0) : 0 ≤ H 3 q ∧ (q∉S → 0<H 3 q) := by
    rw [form]
    have hi : 1 < mark L q := one_lt_exp_iff.mpr (div_pos (neg_pos.mpr n) pos)
    exact ⟨mul_nonneg (sub_pos.mpr hi).le (nonneg q), fun miss =>
      mul_pos (sub_pos.mpr hi) (clear q miss)⟩
  have down (q : ℝ) (n : 0<q) : 0≤-1*H 3 q ∧ (q∉S → 0< -1*H 3 q) := by
    rw [form]
    have hi : mark L q<1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos n) pos)
    dsimp only
    rw [←mul_assoc]
    have r : 0 < -1*(mark L q-1) := by linarith
    exact ⟨mul_nonneg r.le (nonneg q),fun miss => mul_pos r (clear q miss)⟩
  have split := signs S hh (-1) up down
  exact ⟨⟨P,⟨hp,p0,pd⟩,both.1,by linarith [both.2]⟩,
    ⟨H,⟨hh,h0,hd⟩,split.1,by linarith [split.2]⟩⟩

end RingLab.Mixture
