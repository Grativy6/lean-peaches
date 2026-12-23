import Continue

namespace Window.Address
open Window.K Window.Warning Window.Warning.Lift Window.Samples

theorem clip {i j n r : ℕ} (h : n%2^j=r%2^j) (le : i≤j) :
    n%2^i=r%2^i := by
  rw [←Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow _ le),h,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)]

theorem descend {i j n r m t : ℕ} (h : seen m t j n=seen m t j r) (le : i≤j) :
    seen m t i n=seen m t i r := by
  have q := congrArg (· % 2^i) h
  unfold seen at *
  simpa only [shorter _ le] using q

theorem digit_address {n r i a m t : ℕ} (law : Resolves m a t)
    (h : n%2^(a+i)=r%2^(a+i)) : seen m t i n=seen m t i r :=
  ((together law i n r).mp h).2

theorem keep_going {k q s e r : ℕ} (hi : k<2*2^q) (room : e≤s)
    (reg : Regular k q s e r) (c : ℕ) :
    ∃ u, u%2^(q+s)=r%2^(q+s) ∧ Regular k q (s+c) e u := by
  induction c with
  | zero => exact ⟨r,rfl,reg⟩
  | succ c ih =>
    obtain ⟨x,eq,h⟩ := ih
    obtain ⟨y,same,g⟩ := advance hi (by omega) h
    exact ⟨y,(clip same (by omega : q+s≤q+(s+c))).trans eq,g⟩

-- Shift as far as desired without losing the chosen address.
theorem arbitrarily_large {k q l r d : ℕ} (hi : k<2*2^q) (h : 2^d ∣ ways r k)
    (N : ℕ) : ∃ n, N≤n ∧ n%2^l=r%2^l ∧ 2^d ∣ ways n k := by
  let a := q+d+l
  let n := r+2^a*N
  have e : n%2^a=r%2^a := Nat.add_mul_mod_self_left _ _ _
  have near : n%2^(q+d)=r%2^(q+d) := clip e (by unfold a;omega)
  have lown : N≤n := (Nat.le_mul_of_pos_left N (Nat.two_pow_pos a)).trans (by unfold n;omega)
  exact ⟨n,lown,clip e (by unfold a;omega),(fixed_count hi near).mpr h⟩

theorem any_precision {k q s e r : ℕ} (hi : k<2*2^q) (room : e≤s)
    (reg : Regular k q s e r) (d N : ℕ) :
    ∃ u, N≤u ∧ u%2^(q+s)=r%2^(q+s) ∧ 2^d ∣ ways u k := by
  obtain ⟨x,a,g⟩ := keep_going hi room reg d
  have p := dvd_trans (Nat.pow_dvd_pow _ (by omega : d≤s+d+e)) g.1
  obtain ⟨u,l,b,h⟩ := arbitrarily_large (l:=q+s) hi p N
  exact ⟨u,l,b.trans a,h⟩

end Window.Address
