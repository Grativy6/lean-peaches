import HiddenMinimum
import NextPrime

/- Interpret the quantifiers. The *same* rates permit contrary
   answers at every odd composite of sufficient length. -/
noncomputable section
namespace Quantifiers
open HiddenPolicy HiddenMinimum Actual GapWord Hidden Continuations Pattern TwoEnds
variable {w : Rates} {n t D : ℕ}

theorem guarantee :
    robust n w t D ↔ present w t D ∧ n<t ∧ Nat.Prime (t+1) := by
  rw [robust_iff,ClosingRule.candidate,Arithmetic.criterion]
  constructor
  · rintro ⟨⟨l,p⟩,a⟩
    exact ⟨a,by omega,p⟩
  rintro ⟨a,l,p⟩
  exact ⟨⟨by omega,p⟩,a⟩

theorem canonical_read (a : present w t D) (l : 0<t) :
    reads (t+1) (weight w) ↔ Nat.Prime (t+1) := by
  rw [all_visible a.2.2.2]
  exact ⟨Arithmetic.necessary (by omega), Arithmetic.works⟩

theorem separated (a : present w (n+1) D) (odd : (n+2)%2=1)
    (composite : ¬Nat.Prime (n+2)) :
    compatible n w (n+1) D (weight w) ∧ ¬reads (n+2) (weight w) ∧
    ∃ μ, compatible n w (n+1) D μ ∧ reads (n+2) μ ∧
      (∀ p : Word, p.length≤n → μ p=weight w p) ∧
      (∀ p : Word, p.length=n+1 → μ (false::p)=weight w (false::p)) := by
  have h := SplitTree.arranged odd
  exact ⟨regular a (by omega),fun r => composite ((canonical_read a (by omega)).mp r),
    _,⟨Redirect.keeps a.1 h,Redirect.units h a.2.1,split_works h a.2.2.2⟩,
    clears odd w,Redirect.past h,fun _ g => Redirect.holds h g⟩

theorem conflicting :
    design n w t D ∧ ¬robust n w t D ↔
      present w t D ∧ n<t ∧ (t+1)%2=1 ∧ ¬Nat.Prime (t+1) := by
  rw [design_iff,guarantee]
  constructor
  · rintro ⟨⟨a,g,z⟩,r⟩
    have q : ¬Nat.Prime (t+1) := fun p => r ⟨a,g,p⟩
    exact ⟨a,g,z.resolve_left (fun e => q (e.symm ▸ Nat.prime_two)),q⟩
  rintro ⟨a,l,o,c⟩
  exact ⟨⟨a,l,.inr o⟩,fun g => c g.2.2⟩

theorem next_robust : First.first 18 23 := by
  apply (NextPrime.next _ _).mpr
  refine ⟨by decide,by decide,?_⟩
  intro d l p
  by_contra z
  have g : d=20 ∨ d=21 ∨ d=22 := by omega
  rcases g with rfl|rfl|rfl
  · exact (by decide : ¬Nat.Prime 20) p
  · exact (by decide : ¬Nat.Prime 21) p
  · exact (by decide : ¬Nat.Prime 22) p

theorem price_19_turns :
    (∃ w, cheapest 18 w 20 1048577 ∧ ¬robust 18 w 20 1048577) ∧
    (∃ v, ClosingRule.optimum 18 v 22 4194305) ∧
    (∀ v j E, robust 18 v j E → 23≤j+1 ∧ 4194305≤E) := by
  obtain ⟨u,a⟩ := attained 18
  refine ⟨⟨u,a,fun b => (by decide : ¬ Nat.Prime 21) (guarantee.mp b).2.2⟩,
    ClosingRule.construct next_robust,?_⟩
  intro v j E p
  have g := robust_iff.mp p
  have l := next_robust.2 (j+1) g.1
  exact ⟨l,((ClosingRule.costs 22 j).mpr (by omega)).trans (TwoEnds.minimum g.2)⟩

theorem nine (a : present w 8 D) :
    ¬reads 9 (weight w) ∧ ∃ μ, compatible 7 w 8 D μ ∧ reads 9 μ := by
  obtain ⟨_,bad,μ,ok,yes,_⟩ := separated (n:=7) a (by decide) (by decide)
  exact ⟨bad,μ,ok,yes⟩

end Quantifiers
