import UnseenCrest

/-! A client connecting every admissible reader world, including the
two returned by the collision proof, to the actual equations. -/
noncomputable section
namespace RingLab.Mixture
open Real Set MeasureTheory

def horizontal (F : World) (t x y : ℝ) := -y * F.val t (x^2+y^2)
def vertical (F : World) (t x y : ℝ) := x * F.val t (x^2+y^2)

theorem physical (F : World) :
    ∃ p : ℝ → ℝ → ℝ → ℝ, ∀ t ≥ (0:ℝ),
    IntegrableOn (fun r => π*r^3*F.val t (r^2)*F.val t (r^2)) (Ioi (0:ℝ)) ∧
    ∀ x y : ℝ,
    let u := horizontal F t
    let v := vertical F t
    dx u x y + dy v x y = 0 ∧
    deriv (fun z => horizontal F z x y) t + u x y*dx u x y + v x y*dy u x y =
      -dx (p t) x y + (1/2)*lap u x y ∧
    deriv (fun z => vertical F z x y) t + u x y*dx v x y + v x y*dy v x y =
      -dy (p t) x y + (1/2)*lap v x y := by
  obtain ⟨G,sol⟩ := F
  obtain ⟨ι,fi,c,a,h,rfl⟩ := sol
  refine ⟨P c a (1/2),fun t ht => ⟨?_,fun x y => equations c a _ t x y h (by norm_num) ht⟩⟩
  have f : Realized (g c a (1/2)) := ⟨ι,fi,c,a,h,rfl⟩
  exact integrable ht f f

theorem actual_bills : bills original = (π/32,π/512) := by
  have start : classic 0=ω 1 2 := by simp [classic,width]
  have kin : energyAt classic 0=π/32 := by
    rw [energyAt,dot,start,(cross 1 1 (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<2)).2]
    ring
  have last : energyAt classic 3=π/512 := by
    rw [energyAt,dot,at_three,(cross 1 1 (by norm_num : (0:ℝ)<8) (by norm_num : (0:ℝ)<8)).2]
    ring
  exact Prod.ext kin last

theorem equal_velocity_different_peak (S : Finset ℝ) :
    ∃ other : World, measured S original = measured S other ∧
    bills original = (π/32,π/512) ∧ bills other = bills original ∧
    peak original ∧ ¬ peak other := by
  obtain ⟨F,f,e₀,e₃,agree,_,no⟩ := hidden_peak S
  refine ⟨⟨F,f⟩,?_,actual_bills,Prod.ext e₀ e₃,?_,no⟩
  · funext q
    exact agree q.val.1 q.val.2 q.property
  change PeakAtFour (classic 3)
  rw [at_three]; exact reference_peak

end RingLab.Mixture
