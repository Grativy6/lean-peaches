import TwoTones

/-! The target v is one real number. A direct side channel can
supply it. A single additional point evaluation cannot do so. -/
noncomputable section
namespace RingLab.TwoTones

open Real CleanPeaches.CorpusReceipt
open private constrain from TwoTones

theorem direct_side : Decodes grid Signal.v Signal.v := by
  exact (decodes_iff ..).mpr (fun _ _ _ h => h)

theorem one_for_u : Decodes grid Signal.u (fun x => value x (π/2)) := by
  apply (decodes_iff ..).mpr
  intro x y eq extra
  have h := constrain eq extra (by
    rw [show 3*(π/2)=π/2+π by ring,sin_add_pi,sin_pi_div_two]
    norm_num)
  rw [sin_pi_div_two,cos_pi_div_two] at h
  linarith

theorem one_misses_v (g : ℝ) :
    ¬Decodes grid Signal.v (fun x => value x g) := by
  intro dec
  have read := (decodes_iff ..).mp dec
  by_cases z : sin g=0
  · have zero : sin (3*g)=0 := by
      rw [show 3*g=g+(g+g) by ring,sin_add,sin_add,z]
      ring
    have eq := (Prod.mk.inj (same_seven 0 (π/2))).1
    have disagree := read (flat 0) (hidden 0 (π/2)) eq (by
      rw [hidden_value,zero];simp [value,flat])
    simp [flat,hidden] at disagree
  · obtain ⟨a,b⟩ := Prod.mk.inj (same_seven 0 g)
    have disagree := read (flat 0) (hidden 0 g) a b
    simp [flat,hidden,z] at disagree

theorem two_for_v :
    Decodes grid Signal.v (fun x => (value x (π/6),value x (-(π/6)))) := by
  apply (decodes_iff ..).mpr
  intro x y eq extra
  obtain ⟨a,b⟩ := Prod.mk.inj extra
  have pos : sin (3*(π/6)) ≠ 0 := by
    rw [show 3*(π/6)=π/2 by ring,sin_pi_div_two];norm_num
  have h := constrain eq a pos
  have k := constrain eq b (by rw [mul_neg,sin_neg];exact neg_ne_zero.mpr pos)
  rw [sin_neg,cos_neg] at k
  have root : 0<√3 := Real.sqrt_pos.mpr (by norm_num)
  rw [cos_pi_div_six] at h k
  apply mul_right_cancel₀ root.ne'
  linarith

#print axioms direct_side
#print axioms one_for_u
#print axioms one_misses_v
#print axioms two_for_v

end RingLab.TwoTones
