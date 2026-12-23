import SeedIsolation
import LargePrice

noncomputable section
namespace Stripes.Seeds
open Center Density Frequency Finset

variable {k a d j : ℕ}

theorem second_bound (k a : ℕ) :
    High (moment a k 2) (-(2*(Nat.log 2 a:ℤ))) := by
  apply High.sum
  intro i mem
  obtain ⟨ne,bound⟩ := mem_erase.mp mem
  obtain ⟨t,low,exactOrder⟩ := natural_difference ne.symm
  have term := ((weight (mem_range_succ_iff.mp bound)).div exactOrder.sq).high
  apply term.of_le
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [max_eq_left lt.le] at low
    omega
  · rw [max_eq_right gt.le] at low
    have := Lift.log_bound (by omega : 0 < i)
    omega

theorem Candidate.upper (c : Candidate k a d) :
    2*d ≤ a+(k.choose a).factorization 2+2*Nat.log 2 a := by
  have second : Exact (moment a k 2) (padicValRat 2 (moment a k 2)) := ⟨c.second,rfl⟩
  have := second.le (second_bound k a)
  rcases c.window with h|z
  · unfold constantOrder at h
    omega
  · omega

/-- Eliminate depth entirely. The numerator of the unscaled first
    moment has to clear about half the ordinary address. -/
theorem Candidate.precision (c : Candidate k a d) :
    High (moment a k 1) (((a+(k.choose a).factorization 2+1)/2:ℕ) - (Nat.log 2 a:ℤ)) := by
  have := c.upper
  apply c.linear.of_le
  unfold constantOrder
  omega

theorem seed_precision (old : 4 ≤ d) (seed : Seed k a d) :
    High (moment a k 1) (((a+1)/2:ℕ) - (Nat.log 2 a:ℤ)) :=
  (locate old seed).precision.of_le (by omega)

/-- All poles above the address may be removed for the last test.
    There is no upper bound on k in the omission argument. -/
def earlyMoment (a k : ℕ) : ℚ :=
  ∑ i ∈ range a, (w k i:ℚ)/((a:ℚ)-i)

theorem later_term (lt : a < j) (le : j ≤ k) :
    High ((w k j:ℚ)/((a:ℚ)-j)) ((a+1)/2:ℕ) := by
  obtain ⟨t,low,exactOrder⟩ := natural_difference lt.ne
  rw [max_eq_right lt.le] at low
  have := Lift.log_bound (by omega : 0 < j)
  exact ((weight le).div exactOrder).high.of_le (by omega)

theorem tail_high (le : a ≤ k) :
    High (moment a k 1-earlyMoment a k) ((a+1)/2:ℕ) := by
  have sub : range a ⊆ (range (k+1)).erase a := by
    intro i hi
    have := mem_range.mp hi
    exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  simp only [moment,pow_one,earlyMoment,← sum_sdiff_eq_sub sub]
  apply High.sum
  intro i mem
  obtain ⟨inside,out⟩ := mem_sdiff.mp mem
  obtain ⟨diff,low⟩ := mem_erase.mp inside
  exact later_term (by rw [mem_range] at out;omega) (mem_range_succ_iff.mp low)

theorem Candidate.early (c : Candidate k a d) :
    High (earlyMoment a k) (((a+1)/2:ℕ) - (Nat.log 2 a:ℤ)) := by
  have eq := Moments.replace_high ((tail_high c.within).of_le
    (by omega : ((a+1)/2:ℕ) - (Nat.log 2 a:ℤ) ≤ ((a+1)/2:ℕ)))
  exact eq.mp (c.precision.of_le (by omega))

theorem beyond_four (rem : k%2^52=1082027908414798)
    (more : (Window.Roots.places k).card+4 < k) :
    ∃ a, 2^50 ≤ a ∧ a ≤ k ∧ Candidate k a (depth k a) ∧
      High (earlyMoment a k) (((a+1)/2:ℕ) - (Nat.log 2 a:ℤ)) := by
  obtain ⟨i,a,late,_,big,seed⟩ := extra_seed rem more
  have c := locate (by omega) seed
  exact ⟨a,big,c.within,c.atDepth ▸ c,c.early⟩

end Stripes.Seeds
