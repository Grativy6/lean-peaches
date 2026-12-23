import FourteenBits

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {M T L E : ℕ}

/-- The first pair of measurements determines a common residue
    x_n - 2^n*T for every later word, at the requested precision. -/
theorem stable (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) (old : 40 ≤ i)
    (input : Readable a r i k) (next : Readable a r (i+1) l)
    (small : L+26 ≤ i) (cal : Step k l i T L)
    (after : i ≤ n) (first : Readable a r n x) (later : n ≤ M) (last : Readable a r M y) :
    x+2^M*T ≡ y+2^n*T [MOD 2^(n+L)] := by
  induction M,later using Nat.le_induction generalizing y with
  | base =>
    have h := first.equal last base (by omega) (by omega : 1 ≤ n+L) (by omega)
    exact (show x ≡ y [MOD 2^(n+L)] from h).add_right _
  | succ j past ih =>
    obtain ⟨z,prior⟩ := read_some base bit (by omega : 40 ≤ j)
    have step := follows base bit old input next small cal (by omega) prior last
    have link : y ≡ z+2^j*T [MOD 2^(n+L)] :=
      Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : n+L ≤ j+L)) step
    have firstEq := (ih prior).add_right (2^j*T)
    rw [show x+2^j*T+2^j*T=x+2^(j+1)*T by ring,add_right_comm z] at firstEq
    exact firstEq.trans (link.symm.add_right _)

theorem from_longer (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) (old : 40 ≤ i)
    (input : Readable a r i k) (next : Readable a r (i+1) l)
    (small : L+26 ≤ i) (cal : Step k l i T L)
    (after : i ≤ n) (first : Readable a r n x) (later : n+L ≤ M) (last : Readable a r M y) :
    x%2^(n+L)=(y+2^n*T)%2^(n+L) := by
  have step := stable base bit old input next small cal after first (by omega) last
  have zero : 2^(n+L) ∣ 2^M*T := dvd_mul_of_dvd_left (pow_dvd_pow 2 later) _
  have head := (Nat.modEq_zero_iff_dvd.mpr zero).add_left x
  rw [add_zero] at head
  exact head.symm.trans step

/-- Once the low n digits are too small, one further digit set to
    one ends the wait. -/
theorem more_zero (p : Prefix A a n) (s : Stops A x E) (late : n < E) (q : ℕ) :
    n+q < E ↔ x/2^n%2^q=0 := by
  have past := p.old
  have hi := p.limits.2.2.2.1
  have low := s.first n (by omega) late
  have test := s.at_or_above (by omega : 19 ≤ n+q)
  rw [pow_add,Nat.mod_mul] at test
  by_cases empty : x/2^n%2^q=0
  · rw [empty,mul_zero,add_zero] at test
    omega
  have high := Nat.le_mul_of_pos_right (2^n) (Nat.pos_of_ne_zero empty)
  omega

/-- A block is read in the ordinary order with bit n as its
    low end. The correction uses the same T at all positions. -/
def block (y n q : ℕ) := y/2^n%2^q

theorem add_shift (eq : x%2^(n+L)=(y+2^n*T)%2^(n+L)) (width : q ≤ L) :
    x/2^n%2^q=(block y n q+T)%2^q := by
  have short := Deep.trim (Nat.add_le_add_left width n) eq
  have same := Deep.trim (Nat.le_add_right n L) eq
  have digit := (Stripes.Continue.digit_agree same q).mp short
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)] at digit
  rw [digit,block,Nat.mod_add_mod]

theorem zero_test (p : Prefix A a n) (bit : r < 2) (first : Readable a r n x)
    (s : Stops A x E) (delay : n < E) (later : n+14 ≤ M)
    (last : Readable a r M y) (width : q ≤ 14) :
    n+q < E ↔ (block y n q+shift a r)%2^q=0 := by
  have step := from_longer p.base bit (le_refl 40) (at40 p.base bit) (at41 p.base bit)
    (by decide) (calibration p.base bit) p.old first later last
  rw [more_zero p s delay,add_shift step width]

end Stripes.BorrowTime
