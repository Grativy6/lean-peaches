import TotalCopies

noncomputable section
namespace Stripes.Mass
open Finset Slide Phase Density Window.Roots Filter
open Window.Settling (cleared_degree)

variable {b m l t : ℕ}

theorem parity_and_cap (room : reserve b m ^2 < m) (low : 3*l ≤ m) (fit : t ≤ 2^l) :
    deficit (row b m t)%2=deficit b%2 ∧
    deficit b ≤ deficit (row b m t) ∧
    deficit (row b m t) ≤ deficit b+2*available b := by
  obtain ⟨eq,limit⟩ := (range_charge room low).1 t fit
  omega

theorem block_parity (s : Finset ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ b ∈ s, ∀ t ≤ 2^(m/3),
      deficit (row b m t)%2=deficit b%2 := by
  apply (eventually_all_finset s).mpr
  intro b _
  filter_upwards [eventually_room b] with m room t ht
  exact (parity_and_cap room (by omega : 3*(m/3) ≤ m) ht).1

/-- If there is a first odd deficit then no split of that input into
    the low and high words here can meet both numerical conditions. -/
theorem first_odd {k : ℕ} (bad : Odd (deficit k))
    (first : ∀ a < k, ¬ Odd (deficit a)) (smaller : b < k)
    (eq : k=row b m t) (fit : t ≤ 2^(m/3)) : m ≤ reserve b m ^2 := by
  by_contra! room
  have same := (parity_and_cap room (by omega : 3*(m/3) ≤ m) fit).1
  rw [← eq] at same
  exact first b smaller (Nat.odd_iff.mpr (same.symm.trans (Nat.odd_iff.mp bad)))

theorem high_words (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ t ≤ 2^(m/3),
      deficit (row b m t) ≤ 2*b ∧
      deficit (row b m t)%2=deficit b%2 := by
  filter_upwards [eventually_room b] with m room t ht
  obtain ⟨same,_,bound⟩ := parity_and_cap room (by omega : 3*(m/3) ≤ m) ht
  have cap := Density.root_cap b
  exact ⟨bound.trans (by unfold deficit available;omega),same⟩

theorem small_original (le : b ≤ 1) : (places b).card=b ∧ available b=0 := by
  have full : (places b).card=b := by
    have deg := (Parity.monic_degree (cleared_degree b).1).trans (cleared_degree b).2
    exact (Parity.exact_at_one (deg.le.trans le)).trans deg
  exact ⟨full,by unfold available;omega⟩

theorem small_full (le : b ≤ 1) (room : reserve b m ^2 < m) (fit : t ≤ 2^(m/3)) :
    (places (row b m t)).card=row b m t := by
  obtain ⟨full,no⟩ := small_original le
  have bound := (parity_and_cap room (by omega : 3*(m/3) ≤ m) fit).2.2
  rw [no,deficit,deficit,full] at bound
  have cap := Density.root_cap (row b m t)
  omega

theorem consecutive_full :
    ∀ᶠ m : ℕ in atTop, ∀ t ≤ 2^(m/3),
      (places (2^m*t)).card=2^m*t ∧ (places (2^m*t+1)).card=2^m*t+1 := by
  filter_upwards [eventually_room 0,eventually_room 1] with m a b t ht
  exact ⟨by simpa [row] using small_full (by decide : 0 ≤ 1) a ht,
    by simpa [row,add_comm] using small_full (by decide : 1 ≤ 1) b ht⟩

end Stripes.Mass
