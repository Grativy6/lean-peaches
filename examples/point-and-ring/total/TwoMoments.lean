import TwoBills

/-! The same observable function of squared radius extends algebraically
to negative arguments. No negative physical radius is used. The extension
lets us read the *initial* overlap as a moment of the time-three slice. -/
noncomputable section
namespace RingLab.Mixture
open Real Set MeasureTheory
variable {F : Flow}

def density (F : Flow) (r : ℝ) := π*r^3*exp (-(r^2))*F 3 (-4*r^2)

theorem kernel (c : ℝ) {a : ℝ} (ha : 0<a) :
    let H := fun (t : ℝ) => ω c (width a (1/2) t)
    IntegrableOn (density H) (Ioi (0:ℝ)) ∧
    (∫ r in Ioi (0:ℝ), density H r) = π*1*c/(2*(width 2 (1/2) 0+width a (1/2) 0)^2) := by
  let s := a+6
  let b := 2*s/(a+2)
  have hs : 0<s := by unfold s;positivity
  have hb : 0<b := by unfold b;positivity
  let C := c*b^4/s^2
  have eq (r : ℝ) : density (fun t => ω c (width a (1/2) t)) r =
      π*r^3*ω C b (r^2)*ω 1 b (r^2) := by
    have e : exp (-(r^2)/b)*exp (-(r^2)/b) =
        exp (-(r^2))*exp (-(-4*r^2)/s) := by
      rw [←exp_add,←exp_add]
      congr 1
      unfold b s
      field_simp
      ring
    rw [density,show width a (1/2) 3=s by unfold s width; ring]
    unfold C ω
    have k : (c*b^4/s^2)/b^2 * (1/b^2) = c/s^2 := by field_simp
    calc
      _ = π*r^3*(c/s^2)*(exp (-(r^2))*exp (-(-4*r^2)/s)) := by ring
      _ = _ := by rw [←e]; linear_combination -(π*r^3*exp (-(r^2)/b)^2)*k
  have aux := cross C 1 hb hb
  constructor
  · apply (show Integrable _ _ from aux.1).congr
    exact Filter.Eventually.of_forall fun r => (eq r).symm
  simp_rw [eq]
  unfold pairing at aux
  rw [aux.2]
  unfold C b s width
  norm_num
  field_simp
  ring

theorem initial_moment (sol : Realized F) :
    IntegrableOn (density F) (Ioi (0:ℝ)) ∧
    (∫ r in Ioi (0:ℝ), density F r) = overlap F 0 := by
  obtain ⟨ι,fi,c,a,h,rfl⟩ := sol
  let row (i : ι) (t : ℝ) := ω (c i) (width (a i) (1/2) t)
  have int (i : ι) : IntegrableOn (density (row i)) (Ioi (0:ℝ)) := (kernel (c i) (h i)).1
  have e : density (g c a (1/2)) = fun r => ∑ i, density (row i) r := by
    funext r
    unfold density row g
    rw [Finset.mul_sum]
  rw [e]
  refine ⟨integrable_finsetSum _ (fun i _ => int i),?_⟩
  rw [integral_finsetSum _ (fun i _ => int i)]
  have ref : classic 0 = g (fun _ : Unit => 1) (fun _ => 2) (1/2) 0 := by
    funext q; simp [classic,g]
  rw [overlap,dot,ref,energy_pair _ _ _ _ _ _
    (by intro _;norm_num [width]) (fun i => positive (h i) (by norm_num) le_rfl)]
  simp only [Fintype.sum_unique]
  exact Finset.sum_congr rfl fun i _ => (kernel _ (h i)).2

theorem positive_integral {f : ℝ → ℝ} (int : IntegrableOn f (Ioi (0:ℝ)))
    (nonneg : ∀ r>0, 0≤f r)
    (event : ∃ R : ℝ, 0<R ∧ ∀ r>R, 0<f r) :
    0 < ∫ r in Ioi (0:ℝ), f r := by
  apply (integral_pos_iff_support_of_nonneg_ae _ int).mpr
  · obtain ⟨R,pr,h⟩ := event
    have sub : Ioi R ⊆ Function.support f := fun r hr => (h r hr).ne'
    apply lt_of_lt_of_le _ (measure_mono sub)
    rw [Measure.restrict_apply measurableSet_Ioi,inter_eq_self_of_subset_left (Ioi_subset_Ioi pr.le),
      Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using nonneg r hr

end RingLab.Mixture
