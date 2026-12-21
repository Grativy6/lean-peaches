import Exchange

/- Exactly which pasts can no reallocation hide? Quantifying over
   all completions separately for each past matters here. -/
namespace Ends
open Pattern Flow GapWord Masks Hidden TruePair Earned Finset

theorem extreme (p : Word) :
    uniqueCount p ↔ changes p=0 ∨ changes p=p.length := by
  rw [eq_comm (a:=changes p) (b:=p.length),← Nat.choose_eq_one_iff,← total_count,card_eq_one]
  constructor
  · intro u
    refine ⟨p,?_⟩
    ext q
    rw [by_count,mem_singleton]
    exact ⟨fun h => u q h.1 h.2,by rintro rfl; exact ⟨rfl,rfl⟩⟩
  rintro ⟨u,h⟩ q l c
  have a := (by_count p _ _).mpr ⟨rfl,rfl⟩
  have b := (by_count q _ _).mpr ⟨l,c⟩
  rw [h,mem_singleton] at a b
  exact b.trans a.symm

theorem survives {w : Rates} {D : ℕ} {p : Word} (a : optimal w 0 p.length D) :
    (∀ μ, Shows μ w → (∀ n, Hidden.counted μ n D) → history μ p 3) ↔
      changes p=0 ∨ changes p=p.length :=
  (Exchange.sharp a).trans (extreme p)

end Ends
