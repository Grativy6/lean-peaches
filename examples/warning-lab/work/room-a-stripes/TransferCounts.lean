import FourSurvivors

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

def joint (k l a d t : ℕ) (f : Verdict) :=
  count k a d 1 1 t f + count l a d 1 1 t f

theorem both_short (tr : Transfer k a n p d) (r : Reach d p 2 N)
    (pair : Paired a d k l) (stop : stops k a d p N 1 1) (t : ℕ) :
    joint k l a d (t+1) .pending=0 ∧ joint k l a d (t+1) .lost=4^(t+1) := by
  have other := (first_match tr r pair).mpr stop
  have first := one_round tr r stop t
  have second := one_round (tr.reflect pair) r other t
  rw [joint,joint,← waiting,← waiting,← losses,← losses,first,first,second,second,pow_succ]
  omega

theorem together (tr : Transfer k a n p d) (r : Reach d p (1+(t+2)) N)
    (pair : Paired a d k l) (first : ¬stops k a d p N 1 1) (g w : ℕ) :
    3*(total k a d 1 1 (t+2) g w+total l a d 1 1 (t+2) g w)+8*g=
      5*(4^(t+2)*g)+12*w := by
  have earlier := r.earlier (by omega : 2 ≤ 1+(t+2))
  have next := r.earlier (by omega : 3 ≤ 1+(t+2))
  have other := tr.reflect pair
  have more := mt (first_match tr earlier pair).mp first
  have flip := second_flip tr earlier pair first
  by_cases stop : stops k a d p N 2 1
  · have openSide := long_run other r more (fun h => flip.mp h stop) g w
    rw [two_rounds tr next first stop,pow_succ _ (t+1)]
    rw [pow_succ _ (t+1)] at openSide
    linarith only [openSide]
  have openSide := long_run tr r first stop g w
  rw [two_rounds other next more (flip.mpr stop),pow_succ _ (t+1)]
  rw [pow_succ _ (t+1)] at openSide
  linarith only [openSide]

theorem long_counts (tr : Transfer k a n p d) (r : Reach d p (1+(t+2)) N)
    (pair : Paired a d k l) (first : ¬stops k a d p N 1 1) :
    joint k l a d (t+2) .pending=4 ∧
      3*joint k l a d (t+2) .lost+8=5*4^(t+2) := by
  have u := together tr r pair first 0 1
  have v := together tr r pair first 1 0
  rw [waiting,waiting,← joint] at u
  rw [losses,losses,← joint] at v
  omega

/-- Count the two reflected transfer classes together. Each consists of
    4^t words at the chosen horizon. There are at most FOUR undecided
    words in their union. There is no hypothesis on any higher bit. -/
theorem alternatives (tr : Transfer k a n p d) (pair : Paired a d k l)
    (min : 2 ≤ t) (cap : baseOrder d p+3*(1+t) < 2^d) :
    (joint k l a d t .pending=0 ∧ joint k l a d t .lost=4^t) ∨
    (joint k l a d t .pending=4 ∧ 3*joint k l a d t .lost+8=5*4^t) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' min
  have r := reach_of_lt tr cap
  by_cases stop : stops k a d p (2^d-1) 1 1
  · exact Or.inl (both_short tr (r.earlier (by omega)) pair stop (s+1))
  exact Or.inr (long_counts tr r pair stop)

end Stripes.Deep
