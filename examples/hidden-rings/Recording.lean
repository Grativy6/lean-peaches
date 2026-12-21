import EarlyWatch
import Quantifiers

/- Exact start time for indistinguishable recordings. A clock at
   every step on a common realization is a different contract from
   separate tables of counts at each step. -/
noncomputable section
namespace Recording
open GapWord Hidden Pattern Finset Masks Watch WindowPeriod Actual
open HiddenPolicy Continuations TwoEnds
variable {k j n D : ℕ} {μ : Tree} {w : Rates}

theorem by_count_eq (cam : watches k μ w) (u : Word) (f : ℕ) :
    ∑ p ∈ byCount k f, μ (u++p)=∑ p ∈ byCount k f, weight w (u++p) := by
  rw [← sub_eq_zero,← sum_sub_distrib]
  exact SplitTree.regroup (fun p => μ (u++p)-weight w (u++p))
    (fun r _ => by rw [sum_sub_distrib,cam u r f,sub_self])

theorem later (cam : watches k μ w) : watches (k+1) μ w := by
  intro u r f
  by_cases l : r≤k+1
  · rcases eq_or_lt_of_le l with e|e
    · subst r
      cases f with
      | zero =>
        have c := number (k+1) (k+1) 0 le_rfl
        rw [ways] at c
        rw [card_eq_zero.mp c,sum_empty,sum_empty]
      | succ f =>
        rw [moving,sum_image (injective true).injOn,sum_image (injective true).injOn]
        simpa using by_count_eq cam (u++[true]) f
    rw [holding k r f (Nat.le_of_lt_succ e),sum_image (injective false).injOn,
      sum_image (injective false).injOn]
    simpa using cam (u++[false]) r f
  have z : fibre (k+1) r f=∅ := by
    apply eq_empty_of_forall_notMem
    intro p a
    obtain ⟨m,g,_⟩ := (member _ _ _ _).mp a
    have := in_range p
    omega
  rw [z,sum_empty,sum_empty]

theorem forward (cam : watches k μ w) (l : k≤j) : watches j μ w := by
  induction l with
  | refl => exact cam
  | step _ ih => exact later ih

/-- There is a compatible design with the same recorded trajectories
    as the uniform-within-cells assignment, and a unique seam on
    every supported marked ring. -/
def possible (k n : ℕ) (w : Rates) (D : ℕ) :=
  ∃ ν, compatible n w (n+1) D ν ∧ reads (n+2) ν ∧ watches k ν w

theorem room (odd : (n+2)%2=1) : late (n+2) n := by
  intro d a b c
  obtain ⟨j,e⟩ := c
  have f : 3≤j := by
    by_contra! g
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with v|v|v <;> simp [v] at e <;> omega
  have g := Nat.mul_le_mul_left d f
  omega

theorem criterion (a : present w (n+1) D) :
    possible k n w D ↔ (n=0 ∨ (n+2)%2=1) ∧ late (n+2) k := by
  constructor
  · rintro ⟨μ,h,p,c⟩
    have z := (design_iff.mp ⟨a,μ,h,p⟩).2.2
    exact ⟨by omega,EarlyWatch.necessary c a.2.2.2 p⟩
  rintro ⟨z,g⟩
  rcases z with m|m
  · subst n
    exact ⟨weight w,regular a (by decide),(Quantifiers.canonical_read a (by decide)).mpr
      Nat.prime_two,fun _ _ _ => rfl⟩
  have p : late (n+2) (min k n) := fun d x y u => le_min (g d x y u) (room m d x y u)
  obtain ⟨ν,h,r,s,_⟩ := Movie.arrange (min_le_right _ _) p m a
  exact ⟨ν,h,r,forward s (min_le_left _ _)⟩

theorem start_zero (a : present w (n+1) D) :
    possible 0 n w D ↔ Nat.Prime (n+2) := by
  constructor
  · rintro ⟨μ,_,r,h⟩
    apply Nat.prime_def_lt'.mpr
    refine ⟨by omega,?_⟩
    intro d l v u
    have := EarlyWatch.necessary h a.2.2.2 r d l v u
    omega
  exact fun p => ⟨_,regular a (by omega),
    (Quantifiers.canonical_read a (by omega)).mpr p,fun _ _ _ => rfl⟩

theorem twenty_one (a : present w 20 D) :
    possible k 19 w D ↔ 14≤k := by
  rw [criterion a]
  constructor
  · intro p
    exact p.2 7 (by decide) (by decide) (by decide)
  intro t
  refine ⟨Or.inr (by decide),?_⟩
  intro d l v u
  obtain ⟨j,e⟩ := u
  have m : 3≤j := by
    by_contra! g
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with b|b|b <;> rw [b] at e <;> omega
  have := Nat.mul_le_mul_left d m
  omega

end Recording
