import OutsideGuess

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

variable {b r s : ℕ} {S : Finset ℕ}

def immediate (e x : ℕ) := extensions e 5 (x%32) \ extensions e 7 x

theorem base_card (low : x < 128) (size : 7 ≤ e) :
    (immediate e x).card=3*2^(e-7) := by
  have sub : extensions e 7 x ⊆ extensions e 5 (x%32) := by
    intro i h
    obtain ⟨lt,rem⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨lt,by omega⟩
  have short : x%32 < 2^5 := by omega
  rw [immediate,card_sdiff_of_subset sub,extension_count short (by omega),
    extension_count low size,show e-5=e-7+2 by omega,pow_add]
  omega

theorem add_initial (side : x=78 ∨ x=59) (cover : Covers x 7 e S) :
    Covers (x%32) 5 e (immediate e x ∪ S) ∧
      (immediate e x ∪ S).card=3*2^(e-7)+S.card := by
  have le := cover.fits
  have apart : Disjoint (immediate e x) S := by
    apply disjoint_left.mpr
    intro i old mem
    have no := (mem_sdiff.mp old).2
    have lt := cover.small i mem
    have eq := (cover.sound i (by rwa [Nat.mod_eq_of_lt lt])).1
    exact no (mem_filter.mpr ⟨mem_range.mpr lt,eq⟩)
  refine ⟨⟨by omega,?_,?_⟩,by rw [card_union_of_disjoint apart,base_card (by omega) le]⟩
  · intro i mem
    rcases mem_union.mp mem with h|h
    · exact mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1
    exact cover.small i h
  intro k member
  rcases mem_union.mp member with old|extra
  · obtain ⟨positive,no⟩ := mem_sdiff.mp old
    obtain ⟨lt,ending⟩ := mem_filter.mp positive
    have diff : k%2^7≠x := fun same => no (mem_filter.mpr
      ⟨lt,by rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le),same]⟩)
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 5 ≤ e))] at ending
    refine ⟨ending,Run.local_cost (by decide : 10 < 2^7) ?_⟩
    rw [first_loss,ite_eq_left (by omega)]
  obtain ⟨low,cost⟩ := cover.sound k extra
  exact ⟨by omega,cost⟩

theorem parent_fraction (side : x=78 ∨ x=59) (high : exceeds x 7 r s) :
    exceeds (x%32) 5 (3*s+r) (4*s) := by
  obtain ⟨e,S,cover,above⟩ := high
  obtain ⟨both,qty⟩ := add_initial side cover
  refine ⟨e,_,both,?_⟩
  rw [qty,show e-5=e-7+2 by have := cover.fits;omega,pow_add]
  linarith only [above]

/-- All four attractive conditional rates for the whole tree fail
    on finite low-bit tests. The odd pair uses an existence theorem. -/
theorem four_strict :
    exceeds 78 7 11 12 ∧ exceeds 59 7 3 4 ∧
    exceeds 14 5 47 48 ∧ exceeds 27 5 15 16 :=
  ⟨beats78,beats59,parent_fraction (Or.inl rfl) beats78,parent_fraction (Or.inr rfl) beats59⟩

end Stripes.Deep
