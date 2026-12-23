import Ghost
namespace Window.Missing
open Window.K Window.Warning Window.Samples Window.Address Finset

variable {k d b L U N v p s n r : ℕ}

theorem pull_back (low : L≤U) (equal : (support k U d N).card=(support k L d N).card)
    (x : 2^d ∣ ways n k) (y : 2^d ∣ ways r k)
    (same : n%2^L=r%2^L) : n%2^U=r%2^U := by
  have hi : k<2*2^k := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (by omega)
  have nx := arbitrarily_late hi x U N
  have ry := arbitrarily_late hi y U N
  rw [projection low] at equal
  exact card_image_iff.mp equal.symm nx ry ((Nat.mod_mod_of_dvd n
    (Nat.pow_dvd_pow _ low)).trans (same.trans (Nat.mod_mod_of_dvd r (Nat.pow_dvd_pow _ low)).symm))

theorem same14 (lo : 12≤d) (x : 2^d ∣ ways n 14) (y : 2^d ∣ ways r 14)
    (same : n%2^5=r%2^5) : n%2^(d-1)=r%2^(d-1) :=
  pull_back (by omega) ((at_maximum14 lo 0).trans ((drop14 _ 0).mpr lo).symm) x y same

theorem same46 (lo : 11≤d) (x : 2^d ∣ ways n 46) (y : 2^d ∣ ways r 46)
    (same : n%2^9=r%2^9) : n%2^(end46 d)=r%2^(end46 d) :=
  pull_back (by unfold end46;omega)
    ((frontier46 lo 0).1.trans ((drop46 _ 0).mpr lo).symm) x y same

-- Force the opposite conclusion at one bit above the last agreement.
theorem cannot_follow (hi : k<2*2^p) (st : Stable k p s r v)
    (small : r<stride p s) (lo : v≤b) (last : ¬2^(b+1) ∣ ways r k)
    (much : 2^(b+1) ∣ ways n k)
    (same : n%2^(p+s+(b-v+1))=r%2^(p+s+(b-v+1))) : False := by
  have split := (Window.Address.divide_iff (a:=p+s) (L:=b-v+1) n r).mp same
  have e := Nat.mod_eq_of_lt small
  have base := (st.precision hi (n/stride p s) 0 (b-v+1)).mpr (by
    have q := split.2
    unfold stride at small
    rw [Nat.div_eq_of_lt small] at q
    exact q)
  rw [reading,reading,Nat.mul_zero,Nat.add_zero] at base
  have z : r+stride p s*(n/stride p s)=n := by
    have g : n%stride p s=r := split.1.trans e
    rw [←g,Nat.mod_add_div]
  rw [z,show v+(b-v+1)=b+1 by omega] at base
  exact last ((base.dvd_iff (dvd_refl _)).mp much)

end Window.Missing
