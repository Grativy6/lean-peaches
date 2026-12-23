import ThreeLevels

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {h T : ℕ}

/-- Three consecutive input words have a second-order relation. -/
theorem recurrence (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) (old : 40 ≤ n)
    (first : Readable a r n x) (second : Readable a r (n+1) y)
    (third : Readable a r (n+2) z) :
    z+2*x ≡ 3*y [MOD 2^(2*n-25)] := by
  let M := 2^(2*n-25)
  let u := y+M*x-x
  have large : x ≤ y+M*x := by
    have := Nat.le_mul_of_pos_left x (Nat.two_pow_pos (2*n-25));unfold M;omega
  have sum : x+u=y+M*x := Nat.add_sub_of_le large
  have matchY : y ≡ x+u [MOD M] := by rw [sum];simp [Nat.ModEq]
  have p : Prefix (headAt a n) a n := ⟨old,base,rfl⟩
  have same := (diverge base old bit (Nat.lt_succ_self n) (first.early old)
    (second.early (by omega))).1
  have close : x ≡ y [MOD 2^n] := Deep.trim
    (by unfold shared;split_ifs <;> omega : n ≤ shared a r n) same
  have div : 2^n ∣ u := by
    have inside := close.trans (Nat.ModEq.of_dvd
      (pow_dvd_pow 2 (by omega : n ≤ 2*n-25)) matchY)
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right x u)).mp inside
  have next := second.hit
  have later := third.hit
  rw [head_step old] at next
  rw [head_step (by omega : 40 ≤ n+1),head_step old] at later
  have normal := (p.next.dominant.precision
    (parity_of_mod (by omega : 1 ≤ 2*n-25) matchY)
    (by omega : 1 ≤ 2*n-25)).mpr matchY
  have adjusted := (normal.of_le (by omega : 2*(n:ℤ)-27 ≤ _)).add
    (next.of_le (by omega))
  rw [sub_add_cancel] at adjusted
  have parity := parity_of_mod (by decide : 1 ≤ 19) (first.rem.trans third.rem.symm)
  have aux := interpolate p first.hit div adjusted (later.of_le (by omega)) parity
  have copied := aux.symm.add_right (2*x)
  rw [show x+u*3+2*x=3*(x+u) by ring] at copied
  exact copied.trans (matchY.symm.mul_left 3)

def Step (x y n T h : ℕ) := y ≡ x+2^n*T [MOD 2^(n+h)]

theorem propagate (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) (old : 40 ≤ n)
    (first : Readable a r n x) (second : Readable a r (n+1) y)
    (third : Readable a r (n+2) z)
    (small : h+26 ≤ n) (ok : Step x y n T h) : Step y z (n+1) T h := by
  have large := recurrence base bit old first second third
  have atDigit := Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : n+1+h ≤ 2*n-25)) large
  have twice := (show y ≡ x+2^n*T [MOD 2^(n+h)] from ok).mul_left' 2
  rw [← pow_succ',show n+h+1=n+1+h by omega] at twice
  have sum := twice.add_left y
  rw [show y+2*y=3*y by ring,show y+2*(x+2^n*T)=y+2^(n+1)*T+2*x by ring] at sum
  exact Nat.ModEq.add_right_cancel' (2*x) (atDigit.trans sum)

theorem follows (base : a=138 ∨ a=394 ∨ a=650) (bit : r < 2) (old : 40 ≤ n)
    (first : Readable a r n x) (second : Readable a r (n+1) y)
    (small : h+26 ≤ n) (ok : Step x y n T h)
    (le : n ≤ m) (one : Readable a r m k) (two : Readable a r (m+1) l) : Step k l m T h := by
  induction m,le using Nat.le_induction generalizing k l with
  | base =>
    have firstEq := first.equal one base old (by omega : 1 ≤ n+h) (by omega)
    have lastEq := second.equal two base (by omega) (by omega : 1 ≤ n+h) (by omega)
    exact (show l ≡ y [MOD 2^(n+h)] from lastEq.symm).trans
      ((show y ≡ x+2^n*T [MOD 2^(n+h)] from ok).trans
      ((show x ≡ k [MOD 2^(n+h)] from firstEq).add_right _))
  | succ j past ih =>
    obtain ⟨u,read⟩ := read_some base bit (by omega : 40 ≤ j)
    exact propagate base bit (by omega) read one two (by omega) (ih read one)

end Stripes.BorrowTime
