import Rays

/-! An unknown maximum one-plus-μ may concentrate just outside
the sampled radii. The adversary never has to change an earlier report. -/
noncomputable section
namespace RingLab.Probe.Round
open Finset

variable {τ μ a c : ℝ} {N : ℕ}

def high (z : Circle) (a τ : ℝ) := clip z a (2*τ-a)

theorem caps (z : Circle) (_t : 0<τ) (small : τ<1)
    (nonneg : 0≤a) (limit : a≤τ) (use : τ-a≤μ) :
    Bounds μ (scale z a) (high z a τ) := by
  have ord (x : Circle) : scale z a x ≤ high z a τ x :=
    add_le_add le_rfl (min_le_min (by linarith) le_rfl)
  refine ⟨clip_slope z a a,clip_slope z a _,fun x ↦ ?_,fun x ↦ (scale_range nonneg z x).2,
    ord,?_,?_⟩
  · linarith [(scale_range nonneg z x).1]
  · intro x
    have top : high z a τ x ≤ 1-a+(2*τ-a) := add_le_add le_rfl (min_le_left _ _)
    linarith [(scale_range nonneg z x).1]
  intro x
  have top : high z a τ x ≤ 1-a+(2*τ-a) := add_le_add le_rfl (min_le_left _ _)
  unfold height
  linarith [(scale_range nonneg z x).2]

theorem gap (z : Circle) (t : 0<τ) (small : τ<1)
    (nonneg : 0≤a) (limit : a≤τ) (hc : 1≤c) :
    ¬Close τ (roof (scale z a) (high z a τ) c) := by
  let g := scale z a
  let k := high z a τ
  have h : Bounds (τ-a) g k := caps z t small nonneg limit le_rfl
  have low : height g k z=1-a := by
    have eq : high z a τ z=1-a := by
      unfold high clip
      rw [dist_self,mul_zero,min_eq_right (by linarith),add_zero]
    rw [height,show g z=1-a from near_point nonneg z,show k z=1-a from eq];ring
  have upper : height g k (opposite z)=1+τ-a := by
    have e : high z a τ (opposite z)=1-a+(2*τ-a) := by
      rw [high,clip,apart,min_eq_left (by linarith)]
    rw [height,show g (opposite z)=1 from far_point (by linarith) z,
      show k (opposite z)=_ from e]
    ring
  rintro ⟨b,hb,all⟩
  have cost := all z (peak g k c (opposite z)) (opposite z)
    (le_trans (by norm_num) (radius h hc _).1)
  have peak1 := (top h hc z).trans low
  have peak2 := (top h hc (opposite z)).trans upper
  have v : roof g k c b z ≤ 1-a := ((crest_best (turns h hc) z hb.le).1.trans_eq peak1)
  change roof g k c (peak g k c (opposite z)) (opposite z) < roof g k c b z + τ at cost
  linarith

/-- A single finite steepness suffices for all of the requested radii.
No radial derivative bound has been assumed. -/
theorem steep (r : Fin N → ℝ) :
    ∃ c : ℝ, 1≤c ∧ ∀ i, 2<r i → 3 ≤ c*(r i-2) := by
  let weight := fun i ↦ if 2<r i then 3/(r i-2) else 0
  have pos (i) : 0≤weight i := by
    unfold weight
    split
    · exact div_nonneg (by norm_num) (by linarith)
    exact le_rfl
  refine ⟨1+∑ i,weight i,le_add_of_nonneg_right (sum_nonneg (fun i _ ↦ pos i)),?_⟩
  intro i hr
  have cap := single_le_sum (f:=weight) (fun j _ ↦ pos j) (mem_univ i)
  rw [show weight i=3/(r i-2) from if_pos hr] at cap
  exact (div_le_iff₀ (by linarith : 0<r i-2)).mp (by linarith)

theorem narrow {r : ℝ} {g k : Circle → ℝ} (h : Bounds μ g k)
    (hc : 1≤c) (hr : 0≤r) (small : 2<r → 3≤c*(r-2)) (x : Circle) :
    roof g k c r x=ref r*g x := by
  rcases le_or_gt r 2 with le|gt
  · exact below h hc x hr le
  apply max_eq_left
  exact (min_le_right _ _).trans (by
    linarith [h.limit x,h.le x,small gt,mul_nonneg (ref_nonneg hr) (h.gt x).le])

/-- The alternatives realize the failure of any angular cover,
even for arbitrary radii at different angles. -/
theorem witness (t : 0<τ) (small : τ<1) (nonneg : 0≤a) (limit : a≤τ) (use : τ-a≤μ)
    {p : Fin N → Circle} {r e : Fin N → ℝ} (hr : ∀ i, 0≤r i) (he : ∀ i, 0≤e i)
    (z : Circle) (miss : ∀ i, a-2*e i ≤ 4*dist (p i) z) :
    ∃ v, Admits μ v ∧ ¬Close τ v ∧ ∀ i, |ref (r i)-e i-v (r i) (p i)|≤e i := by
  obtain ⟨c,one,fall⟩ := steep r
  have h := caps z t small nonneg limit use
  refine ⟨_,valid h one,gap z t small nonneg limit one,?_⟩
  intro i
  rw [narrow h one (hr i) (fall i),abs_le]
  have low : 1-2*e i≤scale z a (p i) := by
    unfold scale clip
    rw [←sub_le_iff_le_add']
    exact le_min (by linarith [he i]) (by linarith [miss i])
  have cut : 1-scale z a (p i)≤2*e i := by linarith
  have drop := mul_le_of_le_one_left (sub_nonneg.mpr (h.le (p i))) (ref_max (hr i))
  have refhigh := mul_le_of_le_one_right (ref_nonneg (hr i)) (h.le (p i))
  constructor <;> linarith

#print axioms gap
#print axioms steep
#print axioms witness
end RingLab.Probe.Round
