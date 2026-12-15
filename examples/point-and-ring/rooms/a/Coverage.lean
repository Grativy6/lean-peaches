import Gap

/-! Geometry of finitely many powered probes on the circle of one turn. -/
noncomputable section
namespace RingLab.Probe
open Metric MeasureTheory Set

variable {I : Type*} {L U : ℝ} {p : I → Circle} {e : I → ℝ}

theorem arc_length (x : Circle) {r : ℝ} (h : 0 ≤ r) :
    volume.real (closedBall x r) ≤ 2*r := by
  rw [measureReal_def,AddCircle.volume_closedBall,ENNReal.toReal_ofReal (by positivity)]
  exact min_le_right _ _

/-- Closed error bars give open arcs. A finite cover of this compact
circle has positive slack, including when a single arc almost covers. -/
theorem budget_length {s : Finset I} {r : I → ℝ}
    (positive : ∀ i ∈ s, 0 < r i)
    (cover : ∀ z, ∃ i ∈ s, dist (p i) z < r i) :
    1 < ∑ i ∈ s, 2*r i := by
  obtain ⟨j,mem,_⟩ := cover 0
  have ne : s.Nonempty := ⟨j,mem⟩
  let slack := fun i (z : Circle) ↦ r i - dist (p i) z
  let best := s.sup' ne slack
  have cont : Continuous best := Continuous.finset_sup' ne (by intro i _;unfold slack;fun_prop)
  obtain ⟨z,_,low⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cont.continuousOn
  have pos : 0 < best z := by
    obtain ⟨i,hi,good⟩ := cover z
    unfold best
    rw [Finset.sup'_apply,Finset.lt_sup'_iff]
    exact ⟨i,hi,sub_pos.mpr good⟩
  let smaller := fun i ↦ max (r i - best z) 0
  have covers : (Set.univ : Set Circle) ⊆ ⋃ i ∈ s, closedBall (p i) (smaller i) := by
    intro x hx
    have h : best z ≤ best x := low hx
    unfold best at h
    rw [Finset.sup'_apply ne slack x] at h
    obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup' ne (fun i ↦ slack i x)
    rw [eq] at h
    refine mem_iUnion₂.mpr ⟨i,hi,?_⟩
    rw [Metric.mem_closedBall,dist_comm]
    exact (le_sub_comm.mp h).trans (le_max_left _ _)
  calc
    1 = volume.real (Set.univ : Set Circle) := by
      rw [measureReal_def,UnitAddCircle.measure_univ,ENNReal.toReal_one]
    _ ≤ volume.real (⋃ i ∈ s, closedBall (p i) (smaller i)) := measureReal_mono covers (measure_ne_top _ _)
    _ ≤ ∑ i ∈ s, volume.real (closedBall (p i) (smaller i)) :=
      measureReal_biUnion_finset_le s (fun i ↦ closedBall (p i) (smaller i))
    _ < ∑ i ∈ s, 2*r i := by
      apply Finset.sum_lt_sum_of_nonempty ne
      intro i hi
      apply (arc_length (p i) (le_max_right (r i-best z) 0)).trans_lt
      exact mul_lt_mul_of_pos_left (max_lt (sub_lt_self _ pos) (positive _ hi)) two_pos

/-- Place probes at the centres of N equal sectors. -/
def grid {N : ℕ} (i : Fin N) : Circle := ((i.val+1/2:ℝ)/N : ℝ)

theorem mesh {N : ℕ} (h : 0<N) (z : Circle) :
    ∃ i : Fin N, dist (grid i) z ≤ 1 / (2*(N:ℝ)) := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast h
  let t : ℝ := (AddCircle.equivIco 1 0 z).val
  have lift : (t : Circle)=z := AddCircle.coe_equivIco
  obtain ⟨lo,hi⟩ := (AddCircle.equivIco 1 0 z).property
  change 0≤t at lo
  change t<0+1 at hi
  have ne := mul_nonneg lo pos.le
  let i : Fin N := ⟨⌊t*N⌋₊,(Nat.floor_lt ne).mpr (by nlinarith)⟩
  have left : (i.val:ℝ) ≤ t*N := Nat.floor_le ne
  have right : t*N < (i.val:ℝ)+1 := Nat.lt_floor_add_one _
  have small : |((i.val:ℝ)+1/2)/N-t| ≤ 1/(2*(N:ℝ)) := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  refine ⟨i,?_⟩
  rw [←lift,dist_eq_norm,grid,←AddCircle.coe_sub]
  have count : 1 ≤ (N:ℝ) := by exact_mod_cast h
  have half : 1/(2*(N:ℝ)) ≤ |(1:ℝ)|/2 := by rw [abs_one];field_simp;linarith
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (small.trans half)]
  exact small

theorem uniform {N : ℕ} (n : 0<N) (pos : 0≤L) (b : ℝ) (hb : 0≤b)
    (gap : 2*b+L/(2*(N:ℝ)) < U) :
    Reliable U L (@grid N) (fun _ ↦ b) := by
  rw [reliable_iff pos (fun _ ↦ hb)]
  intro z
  obtain ⟨i,hi⟩ := mesh n z
  refine ⟨i,(mul_le_mul_of_nonneg_left hi pos).trans_lt ?_⟩
  rw [←mul_div_assoc,mul_one];linarith

#print axioms budget_length
#print axioms mesh
#print axioms uniform
end RingLab.Probe
