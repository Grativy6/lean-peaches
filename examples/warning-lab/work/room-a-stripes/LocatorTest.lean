import LocatedShape

noncomputable section
namespace Stripes.Locator
open Center Run Frequency Seeds
open Window.Settling (cleared)
open scoped Classical

variable {k a n p d : ℕ}

def enters (k : ℕ) : Prop :=
  place k ≤ k ∧ High (moment (place k) k 1) (target k (place k) (gap k))

def loses (k : ℕ) : Prop := enters k ∧ Pays k (place k) (step k)

/-- A direct address lookup from the allowance. The membership test
    still distinguishes a candidate address from an actual entry. -/
theorem entry_iff (big : 2 ≤ k) (g : Shape a n p) :
    Seed k a d ↔ enters k ∧ a=place k ∧ d=step k := by
  constructor
  · intro seed
    obtain ⟨le,_,high⟩ := (g.criterion seed.1).mp seed
    obtain ⟨base,_,whereAt,whenAt⟩ := locate g seed
    refine ⟨?_,whereAt.symm,whenAt.symm⟩
    rw [enters,whereAt,base]
    exact ⟨le,high⟩
  rintro ⟨⟨le,high⟩,rfl,rfl⟩
  have here := shape big
  exact (here.criterion (here.restrictions k).2.2).mpr ⟨le,rfl,high⟩

theorem exact_loss (big : 2 ≤ k) (g : Shape a n p) (lo : a < 2^d) :
    loss (cleared k) a d=if loses k ∧ a=place k ∧ d=step k then 2 else 0 := by
  have old : 4 ≤ d := by have := g.depth_bound lo;have := g.gap;have := g.length;omega
  by_cases yes : Seed k a d
  · obtain ⟨entered,addr,time⟩ := (entry_iff big g).mp yes
    subst a d
    rcases (fork old yes).2 with ⟨paid,hit⟩|⟨other,_,hit⟩
    · rw [ite_eq_left ⟨⟨entered,paid⟩,rfl,rfl⟩,hit]
    · rw [ite_eq_right (fun h => other h.1.2),hit]
  have free := (last_two le_rfl lo old (g.cap lo k) yes).2.2
  rw [free,ite_eq_right (fun h => yes ((entry_iff big g).mpr ⟨h.1.1,h.2⟩))]

theorem anywhere (big : 2 ≤ k) :
    loses k ↔ ∃ a n p d, Shape a n p ∧ a < 2^d ∧ 0 < loss (cleared k) a d := by
  constructor
  · intro yes
    have g := shape big
    have lo : place k < 2^step k := (g.restrictions k).2.2
    exact ⟨_,_,_,_,g,lo,by rw [exact_loss big g lo,ite_eq_left ⟨yes,rfl,rfl⟩];decide⟩
  · rintro ⟨a,n,p,d,g,lo,hit⟩
    rw [exact_loss big g lo] at hit
    split at hit
    · rename_i good
      exact good.1
    · omega

theorem lower_bound (big : 2 ≤ k) (yes : loses k) :
    (Window.Roots.places k).card+2 ≤ k := by
  obtain ⟨a,n,p,d,g,lo,hit⟩ := (anywhere big).mp yes
  have two := (necessary g lo hit).2
  rw [cleared_loss] at two
  exact places_of_gap (two ▸ loss_le (segment k k) lo)

end Stripes.Locator
