import LongVoices
import NoCheaperList
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

theorem same_lists : ∃ f, Same proposed.toFinset short137 f :=
  record_shape (lift_record checked factorial_bits (by decide))
    short_complete.normal short_complete.present

theorem same_threshold : threshold proposed.toFinset=147 := by
  obtain ⟨_,s⟩ := same_lists
  exact s.top.trans short_numbers.2.1

theorem limits {i : ℕ} (hi : i∈proposed.toFinset) :
    273≤408-rent proposed.toFinset i ∧ 408-rent proposed.toFinset i≤281 := by
  obtain ⟨f,s⟩ := same_lists
  rw [s.rent_eq hi]
  obtain ⟨a,b,_⟩ := short_footing _ (s.maps hi)
  omega

theorem at_274 : (states 137 274 0).card=2816 := (future_zero 274).mpr (by decide)

theorem at_274_width (m : ℕ) : (states 137 274 0).card ≤ 2^m ↔ 12≤m := by
  rw [at_274]
  constructor
  · intro h
    by_contra! lt
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m≤11)
    omega
  · exact fun h => (by decide : 2816≤2^12).trans (Nat.pow_le_pow_right (by decide) h)

end Window.Addresses
