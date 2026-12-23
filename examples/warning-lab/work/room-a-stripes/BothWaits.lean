import MovingLetters

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {E : ℕ}

/-- An infinite tail of zero digits would give a fixed natural input
    at a negative argument. Positivity of the transformed sum forbids it. -/
theorem arbitrarily_late_one (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2)
    (N : ℕ) : ∃ n ≥ N, 46 ≤ n ∧ ∃ y, Readable a r (n+1) y ∧ 2^n ≤ y%2^(n+1) := by
  by_contra! no
  let j := N+46
  have start : 40 ≤ j := by unfold j;omega
  obtain ⟨z,rep⟩ := read_some base bit start
  let k := z%2^j
  have constant (n : ℕ) (le : j ≤ n) (x : ℕ) (h : Readable a r n x) :
      x%2^n=k := by
    induction n,le using Nat.le_induction generalizing x with
    | base => exact h.equal rep base start (by omega) (by omega)
    | succ i past ih =>
      have old : 40 ≤ i := by omega
      have low := no i (by unfold j at past;omega) (by unfold j at past;omega) x h
      obtain ⟨w,read⟩ := read_some base bit old
      have rem := (diverge base old bit (Nat.lt_succ_self i)
        (read.early old) (h.early (by omega))).1
      have agree := Deep.trim (by unfold shared;split_ifs <;> omega :
        i ≤ shared a r i) rem
      rw [ih w read] at agree
      rw [agree,← Nat.mod_eq_of_lt low,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ i))]
  let H := padicValRat 2 (Locator.alternating (distance a) k)+
    2*Nat.log 2 (k+distance a+1)+2
  let m := j+k+H.toNat+1
  have past : j ≤ m := by unfold m;omega
  obtain ⟨x,h⟩ := read_some base bit (by omega : 40 ≤ m)
  have p : Prefix (headAt a m) a m := ⟨by omega,base,rfl⟩
  have hi : k < headAt a m := by have := p.lower;unfold m at *;omega
  have result : (m:ℤ) ≤ H := fixed_bound p h (constant m past x h) hi
  unfold m at result
  omega

theorem high_digit (old : 46 ≤ n) (bit : r < 2) (base : a=138 ∨ a=394 ∨ a=650)
    (x0 : Readable a r n x) (y0 : Readable a r (n+1) y)
    (high : 2^n ≤ y%2^(n+1)) :
    (2^n ≤ x%2^(n+1) ↔ r=0) := by
  obtain ⟨eq,diff⟩ := diverge base (by omega) bit (Nat.lt_succ_self n)
    (x0.early (by omega)) (y0.early (by omega))
  by_cases even : r=0
  · have le : n+1 ≤ shared a r n := by unfold shared;split_ifs <;> omega
    rw [Deep.trim le eq]
    exact iff_of_true high even
  rw [shared,ite_eq_right even] at eq diff
  have nx := Nat.mod_lt x (Nat.two_pow_pos (n+1))
  have ny := Nat.mod_lt y (Nat.two_pow_pos (n+1))
  rw [pow_succ] at nx ny
  have xbit : 2^n ≤ x%2^(n+1) → x%2^(n+1)=2^n+x%2^n := by
    intro h
    have low := Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (Nat.le_succ n))
    rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by rw [pow_succ] at h ⊢;omega)] at low
    rw [pow_succ] at h ⊢ low
    omega
  have ybit := Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (Nat.le_succ n))
  rw [Nat.mod_eq_sub_mod high,Nat.mod_eq_of_lt (by rw [pow_succ] at high ⊢;omega)] at ybit
  exact iff_of_false (by intro h;have := xbit h;omega) even

theorem high_iff (p : Prefix A a n) (stop : Stops A x E) (past : n < E) :
    2^n ≤ x%2^(n+1) ↔ E=n+1 := by
  have old := p.old
  have fit := p.limits.2.2.2.1
  have low := stop.first n (by omega) past
  have next := stop.at_or_above (by omega : 19 ≤ n+1)
  constructor
  · intro h;omega
  intro h
  by_contra! below
  have modEq := Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (Nat.le_succ n))
  rw [Nat.mod_eq_of_lt below] at modEq
  omega

/-- In each family both one digit and more than one digit are
    required at arbitrarily large lengths. -/
theorem both_waits (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) (N : ℕ) :
    ∃ n ≥ N, 46 ≤ n ∧ ∃ x C D W E,
      Lifted.Row (headAt a n) (start a r) (rate a r) x C D W ∧
      Stops (headAt a n) x E ∧ n < E ∧ (E=n+1 ↔ r=0) := by
  obtain ⟨n,big,old,y,h,one⟩ := arbitrarily_late_one base bit N
  have p : Prefix (headAt a n) a n := ⟨by omega,base,rfl⟩
  obtain ⟨x,C,D,W,E,c,s⟩ := stop_exists p bit
  have late := starts_late p bit c.toChoice s (by have := early_bound a;omega)
  exact ⟨n,big,old,x,C,D,W,E,c,s,late,(high_iff p s late).symm.trans
    (high_digit old bit base (read_choice p bit c.toChoice) h one)⟩

end Stripes.BorrowTime
