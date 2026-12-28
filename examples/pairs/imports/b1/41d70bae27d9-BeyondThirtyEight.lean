import Carry

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

theorem starts :
    stops 59 10 7 3 127 2 1 ∧ ¬stops 59 10 7 3 127 1 1 ∧
    ¬stops 78 10 7 3 127 1 1 ∧ ¬stops 78 10 7 3 127 2 1 := by
  have tr : Transfer 59 10 4 3 7 := ten.mpr (by decide)
  have pair : Paired 10 7 59 78 := by unfold Paired Nat.ModEq;decide
  have r : Reach 7 3 3 127 := reach_of_lt tr (by decide)
  have early := r.earlier (by decide : 2≤3)
  have first : indexAt 59 10 7 2 1=3 := by
    simpa [indexAt,addr,leftIndex] using controls_ten.1
  have start := (by_index (initial tr 59 rfl) early).1 first
  have second : Live 59 10 4 3 7 2 1 := ⟨tr,by decide,by decide,first⟩
  have close := (by_index second r).2 sample59
  exact ⟨close,start,mt (first_match tr early pair).mp start,
    mt (second_flip tr early pair start).mp (not_not.mpr close)⟩

theorem finished (t g w : ℕ) :
    4*total 59 10 7 1 1 (t+2) g w=3*(4^(t+2)*g) := by
  have tr : Transfer 59 10 4 3 7 := ten.mpr (by decide)
  have r : Reach 7 3 3 127 := reach_of_lt tr (by decide)
  rw [two_rounds tr r starts.2.1 starts.1]
  ring

theorem four_left (t g w : ℕ) (late : 2≤t) (cap : t≤41) :
    12*total 78 10 7 1 1 t g w+32*g=11*(4^t*g)+48*w := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' late
  have tr : Transfer 78 10 4 3 7 := ten.mpr (by decide)
  have room : Wider 10 7 3 (1+(j+2)) 127 := by
    refine ⟨by decide,by decide,.inr ⟨rfl,rfl,rfl,rfl,?_⟩⟩
    omega
  exact long_run_wide tr room starts.2.2.1 starts.2.2.2 g w

theorem through_forty_one (t : ℕ) (min : 2≤t) (max : t≤41) : TwoSides 59 78 10 7 t := by
  by_cases old : t≤38
  · exact at_ten min old
  have p := four_left t 0 1 min max
  have q := four_left t 1 0 min max
  rw [waiting] at p
  rw [losses] at q
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' min
  have a := finished j 0 1
  have b := finished j 1 0
  rw [waiting] at a
  rw [losses] at b
  unfold TwoSides
  omega

theorem untouched (t g w : ℕ) (late : 2≤t) :
    4*total 59 10 7 1 1 t g w=3*(4^t*g) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' late
  exact finished j g w

end Stripes.Deep
