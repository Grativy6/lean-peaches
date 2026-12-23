import RunCap

noncomputable section
namespace Stripes.Run
open Center Density Frequency Flow Seeds Window.Settling
open scoped Classical

variable {a n p k d : ℕ}

/-- Exact order threshold on the unscaled finite sum. -/
def target (k a p : ℕ) : ℤ := (cost k a:ℤ)-level k a p

theorem Shape.restrictions (g : Shape a n p) (k : ℕ) :
    0 ≤ target k a p ∧ a ≤ tri (level k a p+1) ∧ a < 2^level k a p := by
  have gap := g.gap
  have len := g.length
  have low := g.size.1
  have large := Nat.lt_two_pow_self (n:=p)
  have tall := g.mature k
  have bound : a ≤ 2*level k a p := by unfold level cost;omega
  refine ⟨by unfold target level cost;omega,?_,
    g.size.2.1.trans_le (Nat.pow_le_pow_right (by decide) tall.le)⟩
  have h : 2*level k a p ≤ tri (level k a p+1) := by
    unfold tri
    have : 4*level k a p ≤ (level k a p+1)*(level k a p+1+1) := by nlinarith
    omega
  exact bound.trans h

theorem Shape.criterion (g : Shape a n p) (lo : a < 2^d) :
    Seed k a d ↔ a ≤ k ∧ d=level k a p ∧ High (moment a k 1) (target k a p) := by
  have old : 4 ≤ d := by have := g.depth_bound lo;have := g.gap;have := g.length;omega
  rw [seed_iff old (g.cap lo k)]
  constructor
  · intro c
    have eq := (g.position c).1
    refine ⟨c.within,eq,c.linear.of_le ?_⟩
    unfold target constantOrder cost
    omega
  · rintro ⟨le,rfl,hit⟩
    have nonnegative := hit.of_le (g.restrictions k).1
    refine ⟨le,(g.restrictions k).2.1,(g.second nonnegative).ne,
      (g.level_eq nonnegative).symm,hit.of_le ?_⟩
    unfold target constantOrder cost
    omega

theorem Shape.loss (g : Shape a n p) (lo : a < 2^d) :
    Stripes.loss (cleared k) a d =
    if a ≤ k ∧ d=level k a p ∧ High (moment a k 1) (target k a p) ∧ Pays k a d
    then 2 else 0 := by
  have old : 4 ≤ d := by have := g.depth_bound lo;have := g.gap;have := g.length;omega
  by_cases hit : Seed k a d
  · obtain ⟨le,eq,high⟩ := (g.criterion lo).mp hit
    rcases (fork old hit).2 with ⟨yes,value⟩|⟨no,_,value⟩
    · rw [ite_eq_left ⟨le,eq,high,yes⟩,value]
    · rw [ite_eq_right (fun h => no h.2.2.2),value]
  have none : ¬(a ≤ k ∧ d=level k a p ∧ High (moment a k 1) (target k a p) ∧ Pays k a d) :=
    fun h => hit ((g.criterion lo).mpr ⟨h.1,h.2.1,h.2.2.1⟩)
  rw [ite_eq_right none]
  exact (last_two le_rfl lo old (g.cap lo k) hit).2.2

/-- In the odd case of C+p+1, payment follows from the first
    digit. Exact agreement at the target also suffices in either case. -/
theorem Shape.direct (g : Shape a n p) (le : a ≤ k)
    (hit : High (moment a k 1) (target k a p))
    (bits : Odd (cost k a+p+1) ∨ Exact (moment a k 1) (target k a p)) :
    Stripes.loss (cleared k) a (level k a p)=2 := by
  have lo := (g.restrictions k).2.2
  have seed := (g.criterion lo).mpr ⟨le,rfl,hit⟩
  have old : 4 ≤ level k a p := by have := g.mature k;have := g.gap;have := g.length;omega
  have force : Exact (moment a k 1) (constantOrder k a-level k a p) ∨
      2*(level k a p:ℤ)+padicValRat 2 (moment a k 2) < constantOrder k a := by
    rcases bits with odd|precise
    · right
      rw [(g.second (hit.of_le (g.restrictions k).1)).eq]
      obtain ⟨u,odd⟩ := odd
      unfold level constantOrder cost
      unfold cost at odd
      omega
    · left
      convert precise using 1
      unfold target constantOrder cost
      omega
  exact (paid_seed seed ((fork old seed).1.mp (forced_unit old seed force).pays)).1

end Stripes.Run
