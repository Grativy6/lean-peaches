import SeparatedSlope

noncomputable section
namespace Stripes.Reentry
open Center Density Frequency Moments Finset Run Seeds

variable {A a n p d m N k l b e y j t u q D B W : ℕ}

open Stripes.Continue Deep

theorem middle_term (s : Live k a n p d m y) :
    Exact ((w k a:ℚ)/((y:ℚ)*y) - (w k a:ℚ)/((y:ℚ)*((y+2^m:ℕ):ℚ)))
      ((baseOrder d p:ℤ)+m) := by
  have charge : Exact (w k a:ℚ) (baseOrder d p) := by
    rw [← s.root.price.1,Run.cost,Nat.cast_add]
    exact weight s.root.terms.2.2.2.1
  have step : Exact ((2:ℚ)^m) m := by simpa using pow_cost m 1
  have odd := odd_price s.odd
  have extra := odd_price (Deep.odd_right s.odd s.pos)
  have eq : (w k a:ℚ)/((y:ℚ)*y) - (w k a:ℚ)/((y:ℚ)*((y+2^m:ℕ):ℚ)) =
      (w k a:ℚ)*2^m / ((y:ℚ)*y*((y+2^m:ℕ):ℚ)) := by
    have := odd.ne
    have other := extra.ne
    field_simp
    push_cast
    ring
  rw [eq]
  simpa using (charge.mul step).div ((odd.mul odd).mul extra)

/-- When no extensions keep a pair together, the exact next
    quadratic order is determined by the step number alone. -/
theorem at_stop (s : Live k a n p d m y) (r : Reach d p (m+1) N)
    (stop : stops k a d p N m y) :
    Exact (moment (addr a d y) k 2) ((m:ℤ)-p-1) := by
  have power : Exact ((2:ℚ)^d) d := by simpa using pow_cost d 1
  have tail := (power.mul power).high.mul (square_tail s r)
  rw [mul_sub,truncated s r] at tail
  have step := slope_error s r.short
  have diff := (middle_term s).add step
  rw [mul_sub,← add_sub_add_comm] at diff
  have high := diff.add stop
  rw [Deep.slope,sub_add_cancel] at high
  have result := high.add (tail.of_le (by have := s.root.terms;unfold baseOrder;omega))
  rw [add_comm,sub_add_cancel] at result
  have endVal := result.div (power.mul power)
  rw [mul_div_cancel_left₀ _ (power.mul power).ne] at endVal
  exact (show (baseOrder d p:ℤ)+m-(d+d)=m-(p:ℤ)-1 by
    have := s.root.terms;unfold baseOrder;omega) ▸ endVal

theorem separated (s : Live k a n p d m y) (r : Reach d p (m+1) N)
    (seen : indexAt k a d (m+1) y=2) :
    Exact (moment (addr a d y) k 2) ((m:ℤ)-p-1) := by
  apply at_stop s r
  rw [s.stops_iff (r.earlier (Nat.le_succ _))]
  have q := (s.decision r).2.2
  rw [seen,show 2-1=1 by decide] at q
  generalize z : indexAt k a d (m+1) (y+2^m)-1=j at q
  cases q with
  | separate l h => exact iff_of_true l h

theorem live_equal (s : Live k a n p d m y) (other : Live l a n p d m y)
    (r : Reach d p m N) (same : k%2^d=l%2^d) :
    k%2^(widthAt d m)=l%2^(widthAt d m) := by
  have big := ((other.minimum r).1).sub (s.minimum r).1
  exact (s.root.same_bits (fits s.root r.cover) r.short s.odd same (2*(m-1))).mp
    (big.of_le (by have := s.pos;omega))

theorem no_more_three (s : Live k a n p d m y) (r : Reach d p (m+1) N)
    (seen : indexAt k a d (m+1) y=2) (other : Live l a n p d m y)
    (same : k%2^d=l%2^d) :
    indexAt l a d (m+1) y ≤ 2 := by
  have earlier := r.earlier (Nat.le_succ _)
  have agreed := live_equal other s earlier same.symm
  obtain ⟨u,v,rule,_⟩ := s.classify r
  have atK := congrArg Prod.fst (rule.rule _ rfl)
  have atL := congrArg Prod.fst (rule.rule _ agreed)
  simp only [pairAt] at atK atL
  rw [seen] at atK
  have equal : u%2=v%2 := by
    unfold outcome at atK
    split_ifs at atK <;> simp at atK;omega
  rw [atL,outcome,ite_eq_left equal]
  split <;> decide

end Stripes.Reentry
