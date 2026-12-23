import ShortBand
import OneToOne

namespace Window.Missing
open Window.K Window.Warning Window.Samples Window.Roots Finset

variable {k p s d c L U N b n r : ℕ} {xs : List Seed}

theorem lowers (n : ℕ) (le : c≤d) (h : 2^d ∣ ways n k) : 2^c ∣ ways n k :=
  dvd_trans (Nat.pow_dvd_pow _ le) h

theorem grows_width (wide : L≤U) (k d N : ℕ) :
    (support k L d N).card≤(support k U d N).card := by
  rw [projection wide]
  exact card_image_le

theorem stronger (le : c≤d) (k L N : ℕ) :
    support k L d N ⊆ support k L c N := by
  intro a h
  obtain ⟨x,v,o,rfl⟩ := support_iff.mp h
  exact support_iff.mpr ⟨x,v,lowers x le o,rfl⟩

-- A collision in an L-bit bucket that splits at U proves a strict
-- increase, even if both displayed witnesses were below the cutoff.
theorem strict_change (wide : L≤U) (hits : 2^d ∣ ways n k) (hit : 2^d ∣ ways r k)
    (agree : n%2^L=r%2^L) (split : n%2^U≠r%2^U) (N : ℕ) :
    (support k L d N).card<(support k U d N).card := by
  have hi : k<2*2^k := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (by omega)
  have x := arbitrarily_late hi hits U N
  have y := arbitrarily_late hi hit U N
  rw [projection wide]
  refine lt_of_le_of_ne card_image_le ?_
  intro eq
  apply split
  apply card_image_iff.mp eq x y
  exact (Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow _ wide)).trans
    (agree.trans (Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow _ wide)).symm)

theorem extra_reading (hi : k<2*2^p) (checked : xs.all (valid k p s)=true)
    (low : L≤p+s) (ok : 2^d ∣ ways n k) (out : n%2^L∉proj xs L) (N : ℕ) :
    (proj xs L).card<(support k L d N).card := by
  have sub := entire hi checked d N low
  refine card_lt_card ⟨sub,?_⟩
  intro rev
  exact out (rev (arbitrarily_late hi ok L N))

theorem short14 (weak : d<12) (N : ℕ) :
    12<(support 14 5 d N).card := by
  rw [←count14.1]
  apply extra_reading (by decide) verified14 (by decide)
    (lowers 138 (by omega : d≤11) extra14)
  exact count14.2.2.2

theorem short46 (weak : d<11) (N : ℕ) :
    44<(support 46 9 d N).card := by
  rw [←count46.1]
  apply extra_reading (by decide) verified46 (by decide)
    (lowers 10 (by omega : d≤10) extra46)
  exact count46.2.2.2

theorem drop14 (d N : ℕ) : (support 14 5 d N).card=12 ↔ 12≤d := by
  constructor
  · exact fun eq => le_of_not_gt fun h => (short14 h N).ne eq.symm
  · intro l;rw [at14 l,count14.1]

theorem drop46 (d N : ℕ) : (support 46 9 d N).card=44 ↔ 11≤d := by
  constructor
  · exact fun eq => le_of_not_gt fun h => (short46 h N).ne eq.symm
  · intro l;rw [at46 l,count46.1]

theorem weak14 (l : 5≤L) (h : d<12) (N : ℕ) : 12<(support 14 L d N).card :=
  (short14 h N).trans_le (grows_width l _ _ _)

theorem weak46 (l : 9≤L) (h : d<11) (N : ℕ) : 44<(support 46 L d N).card :=
  (short46 h N).trans_le (grows_width l _ _ _)

end Window.Missing
