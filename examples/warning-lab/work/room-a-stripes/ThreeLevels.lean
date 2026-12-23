import AffineStep

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

/-- Enough precision to follow adjacent words and one extra
    difference. Actual entry words carry more than this. -/
structure Readable (a r n x : ℕ) : Prop where
  rem : x%2^19=start a r
  hit : High (moment (headAt a n) x 1) (2*(n:ℤ)-27)

theorem lower (p : Prefix A a n) : 4*n ≤ A+22 := by
  have grow (m : ℕ) (late : 40 ≤ m) : 4*m ≤ 2^m-2^40+160 := by
    induction m,late using Nat.le_induction with
    | base => decide
    | succ i old ih =>
      have := Nat.pow_le_pow_right (by decide : 0<2) old
      rw [pow_succ]
      omega
  have := grow n p.old
  have := p.limits
  omega

theorem read_choice (p : Prefix A a n) (bit : r < 2)
    (c : Choice A (start a r) (rate a r) x C D W) :
    Readable a r n x := by
  have := lower p
  have := c.large
  have := c.prices
  have := p.info bit
  exact ⟨c.same,by rw [← p.eq];exact c.high.of_le (by omega)⟩

theorem read_some (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) (lo : 40 ≤ n) :
    ∃ x, Readable a r n x := by
  have p : Prefix (headAt a n) a n := ⟨lo,base,rfl⟩
  obtain ⟨_,_,_,_,c⟩ := (p.window bit).choose
  exact ⟨_,read_choice p bit c⟩

theorem Readable.early (h : Readable a r n x) (old : 40 ≤ n) : agrees a n r x :=
  ⟨h.rem,h.hit.of_le (by omega)⟩

theorem Readable.equal (h : Readable a r n x) (h' : Readable a r n y)
    (base : a=138 ∨ a=394 ∨ a=650) (old : 40 ≤ n) (pos : 1 ≤ e) (endBit : e ≤ 2*n-25) :
    x%2^e=y%2^e := by
  have p : Prefix (headAt a n) a n := ⟨old,base,rfl⟩
  have parity := parity_of_mod (by decide : 1 ≤ 19) (h.rem.trans h'.rem.symm)
  exact (p.dominant.precision parity pos).mp ((h'.hit.sub h.hit).of_le (by omega))

theorem move_value (p : Prefix A a n) (old : High (moment A y 1) (2*(n:ℤ)-27))
    (same : y ≡ x [MOD 2^(2*n-25)]) : High (moment A x 1) (2*(n:ℤ)-27) := by
  have pos : 1 ≤ 2*n-25 := by have := p.old;omega
  have delta := (p.dominant.precision (parity_of_mod pos same) pos).mpr same
  simpa using (delta.of_le (by have := p.old;omega : 2*(n:ℤ)-27 ≤ _)).add old

theorem interpolate (p : Prefix A a n) (old : High (moment A x 1) (2*(n:ℤ)-27))
    (dv : 2^n ∣ z) (next : High (moment (A+2^n) (x+z) 1) (2*(n:ℤ)-27))
    (later : High (moment (A+2^n+2^(n+1)) y 1) (2*(n:ℤ)-27))
    (parity : x%2=y%2) :
    (x+z*3) ≡ y [MOD 2^(2*n-25)] := by
  have val := line p dv old next 3
  have eq : A+2^n*3=A+2^n+2^(n+1) := by rw [pow_succ];omega
  rw [walk,eq] at val
  have target := p.next.next
  have charge := tail p target (by omega) (x+z*3)
  have sum := charge.add val
  rw [sub_add_cancel] at sum
  have small := p.old
  have odd : (x+z*3)%2=y%2 := by
    have := dvd_trans (dvd_pow_self 2 (by omega : n≠0)) dv
    omega
  exact (target.dominant.precision odd (by omega : 1 ≤ 2*n-25)).mp
    ((later.sub sum).of_le (by omega))

end Stripes.BorrowTime
