import Radial

/-! Stagger two equally spaced arrays by half a sector. The nearest
two probes can then be chosen with a combined gap of half a sector,
rather than a full sector. -/
noncomputable section
namespace RingLab.Probe
open Real

def rim {N : ℕ} (i : Fin N) : Circle := ((i.val:ℝ)/N : ℝ)

private theorem dist_le (x y : ℝ) :
    dist (x : Circle) (y : Circle) ≤ |x-y| := by
  rw [dist_eq_norm,←AddCircle.coe_sub,UnitAddCircle.norm_eq]
  simpa only [Int.cast_zero,sub_zero] using (round_le (x-y) 0)

private theorem edge {N m : ℕ} (n : 0<N) (hm : m≤N) :
    ∃ j : Fin N, rim j=((m:ℝ)/N : ℝ) := by
  rcases hm.lt_or_eq with a|rfl
  · exact ⟨⟨m,a⟩,rfl⟩
  exact ⟨⟨0,n⟩,by simp [rim,div_self (by positivity : (m:ℝ)≠0),AddCircle.coe_period]⟩

theorem stagger {N : ℕ} (n : 0<N) (z : Circle) :
    ∃ i j : Fin N, dist (grid i) z+dist (rim j) z ≤ 1/(2*(N:ℝ)) := by
  have pos : 0<(N:ℝ) := by exact_mod_cast n
  let t : ℝ := (AddCircle.equivIco 1 0 z).val
  have lift : (t : Circle)=z := AddCircle.coe_equivIco
  obtain ⟨lo,hi⟩ := (AddCircle.equivIco 1 0 z).property
  change 0≤t at lo
  change t<0+1 at hi
  have ne := mul_nonneg lo pos.le
  let i : Fin N := ⟨⌊t*N⌋₊,(Nat.floor_lt ne).mpr (by nlinarith)⟩
  have left : (i.val:ℝ)/N ≤ t := (div_le_iff₀ pos).mpr (Nat.floor_le ne)
  have right : t < ((i.val:ℝ)+1)/N := (lt_div_iff₀ pos).mpr (Nat.lt_floor_add_one _)
  rw [←lift]
  rcases le_total t (((i.val:ℝ)+1/2)/N) with before|after
  · refine ⟨i,i,(add_le_add (dist_le _ _) (dist_le _ _)).trans ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr before),abs_of_nonpos (sub_nonpos.mpr left)]
    field_simp
    linarith
  obtain ⟨j,hj⟩ := edge n (show i.val+1≤N from i.isLt)
  push_cast at hj
  refine ⟨i,j,?_⟩
  rw [hj]
  apply (add_le_add (dist_le _ _) (dist_le _ _)).trans
  rw [abs_of_nonpos (sub_nonpos.mpr after),abs_of_nonneg (sub_nonneg.mpr right.le)]
  field_simp
  linarith

/-- A whole-circle lower bound for the difference of two speeds
from a concrete readout on staggered arrays. -/
theorem endorse {N : ℕ} (n : 0<N) {L e u v : ℝ} (hl : 0≤L)
    (mid : World (@grid N) (fun _ ↦ e) L) (side : World (@rim N) (fun _ ↦ e) L)
    (lo : ∀ i, u ≤ mid.read i) (hi : ∀ j, side.read j ≤ v)
    (margin : 2*e+L/(2*(N:ℝ)) < u-v) :
    ∀ z, side.field z < mid.field z := by
  intro z
  obtain ⟨i,j,near⟩ := stagger n z
  have span := mul_le_mul_of_nonneg_left near hl
  rw [mul_add,←mul_div_assoc,mul_one] at span
  have a := mid.slope (grid i) z
  have b := side.slope z (rim j)
  rw [dist_comm z] at b
  linarith [lo i,hi j,(abs_le.mp (mid.fits i)).2,(abs_le.mp (side.fits j)).1]

/-- A detector receiving any reports consistent with speeds U, V
has room for error from the source and from the alternative. -/
theorem separated {N : ℕ} (n : 0<N) {L e U V : ℝ} (hl : 0≤L)
    (mid : World (@grid N) (fun _ ↦ e) L) (side : World (@rim N) (fun _ ↦ e) L)
    (origin : ∀ i, |mid.read i-U|≤e) (outer : ∀ j, |side.read j-V|≤e)
    (margin : 4*e+L/(2*(N:ℝ)) < U-V) :
    ∀ z, side.field z < mid.field z :=
  endorse n (u:=U-e) (v:=V+e) hl mid side
    (fun i ↦ by linarith [(abs_le.mp (origin i)).1])
    (fun j ↦ by linarith [(abs_le.mp (outer j)).2]) (by linarith)

#print axioms stagger
#print axioms endorse
#print axioms separated
end RingLab.Probe
