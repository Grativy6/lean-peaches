import Duty
import Equality
namespace Window.Witness
open Window.K Window.Warning Window.Block

theorem small_except {n : ℕ} (h : smallPart n) (ne : n≠33) : strong n := by
  obtain ⟨p,d,w,eq,lo⟩ := h
  exact by_contra fun fail => lo.not_gt (remaining p ne fail eq)

theorem small_injection {x y : ℕ} (a : smallPart x) (b : smallPart y)
    (p : x≠33) (q : y≠33) (same : x%16=y%16) : x=y :=
  lone (small_except a p) (small_except b q) same

theorem true_subset {n : ℕ} (hit : Extra n 16) : smallPart n := by
  obtain ⟨p,b,e⟩ := (power_iff _ _).mp hit
  exact ⟨p,b,1,by rwa [Nat.mul_one],Nat.one_le_two_pow⟩

theorem witnessed : 33∈{n | smallPart n} ∧ Set.Finite {n | smallPart n} ∧
    {n | smallPart n}.ncard≤17 := ⟨true_subset (halfway _),usual⟩

set_option exponentiation.threshold 1200000 in
theorem no_false {x : ℕ} (earlyRow : early x) (claim : smallPart x) : x=33 := by
  by_contra ne
  have s := small_except claim ne
  have px := s.1
  exact earlyRow.not_ge ((Nat.le_log2 (by omega : x≠0)).mp (late s))

theorem sample_costs :
    minimum 16 15 5=7458 ∧ minimum 16 15 179515=1643108 ∧
    minimum 16 15 317810=2858744 ∧ minimum 16 15 642368=5688607 := by decide +kernel

theorem unique_excess {n : ℕ} (hi : early n) :
    (ways n 16).trailingZeros=n.log2+27 ↔ n=33 := by
  refine ⟨fun e => (unique_record n hi).mp (by omega),?_⟩
  rintro rfl
  rw [(odd_half 16).1]
  decide +kernel

theorem second_iff {n : ℕ} (hi : early n) :
    (ways n 16).trailingZeros=n.log2+18 ↔ second n := by
  refine ⟨?_,fun h => (three_depths _ h).1⟩
  intro h
  have dv := (true_depth (positive n 16)).1
  rw [h] at dv
  rcases (winners _ hi).mp dv with e|a
  · have := (unique_excess hi).mpr e
    omega
  · exact a

end Window.Witness
