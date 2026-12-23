import SevenPrice

noncomputable section
namespace Stripes.Seven
open Center Slide SquareTest Expansion
open Moments (mul_scale replace_high high_int)

variable {z u e m : ℕ}

def unitWidth (m : ℕ) := 2^(m-2)
def jump (m u : ℕ) := 64*unitWidth m*u
def input (m u : ℕ) := 1+2^m*(unitWidth m+u)
def reading (m u e : ℕ) := shortMoment (input m u) (7+jump m u) (4*m+e)

theorem bottom_exact (price : Exact (z:ℚ) ((m:ℤ)+4)) :
    Exact (bottom z 7) ((m:ℤ)+8) := by
  have move (v d : ℕ) (low : d ≤ 2) (base : Exact (v:ℚ) d) :
      Exact ((z:ℚ)+v) d := by
    rw [add_comm]
    exact base.add (price.high.of_le (by omega))
  have six : Exact ((6:ℕ):ℚ) ((1:ℕ):ℤ) := by
    convert (exact_two 1).mul (exact_odd (by decide : Odd (3:ℕ))) using 1 <;> norm_num
  have a := (move 1 0 (by decide) (exact_odd (by decide))).mul price
  have b := (move 2 1 (by decide) (by simpa using exact_two 1)).mul a
  have c := (move 3 0 (by decide) (exact_odd (by decide))).mul b
  have d := (move 4 2 (by decide) (by convert exact_two 2 using 1;norm_num)).mul c
  have e := (move 5 0 (by decide) (exact_odd (by decide))).mul d
  have f := (move 6 1 (by decide) six).mul e
  have g := (move 7 0 (by decide) (exact_odd (by decide))).mul f
  convert g using 1 <;> first | rfl | omega

theorem linear_room (large : 28 ≤ m) : 5*m < 2^m := by
  induction m,large using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ];omega

theorem width_price (late : 28 ≤ m) : Exact (unitWidth m:ℚ) ((m:ℤ)-2) := by
  rw [unitWidth,Nat.cast_pow,Nat.cast_ofNat]
  convert exact_two (m-2) using 1
  omega

theorem jump_price (late : 28 ≤ m) (odd : Odd u) : Exact (jump m u:ℚ) ((m:ℤ)+4) := by
  rw [jump,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  convert ((exact_two 6).mul (width_price late)).mul (exact_odd odd) using 1
  · norm_num
  · omega

theorem four_width (late : 28 ≤ m) : 4*unitWidth m=2^m := by
  rw [unitWidth,show 4=2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega)]

/-- The complete cutoff sum at sample 7 is tested by one translated square.
    Both implications use the very same address. -/
theorem criterion (late : 28 ≤ m) (odd : Odd u) (extra : e+4 ≤ m) :
    High (reading m u e) (↑(2*m+e:ℕ)) ↔ 2^(m+e) ∣ check (unitWidth m) u := by
  let L := unitWidth m
  let z := jump m u
  let N := 4*L*(u+L)
  let J := 4*m+e-7
  have pow : 4*L=2^m := four_width late
  have cost : 2^m ∣ N := by unfold N;rw [pow];exact dvd_mul_right _ _
  have positive : 0<u := by obtain ⟨d,eq⟩ := odd;omega
  have pos : 0<L := Nat.two_pow_pos _
  have live : 2^m ≤ N := by unfold N;rw [pow];exact Nat.le_mul_of_pos_right _ (by omega)
  have near : Exact (z:ℚ) ((m:ℤ)+4) := jump_price late odd
  have big : 2^m ≤ z := by
    have := Nat.le_mul_of_pos_right (64*L) positive
    change 2^m ≤ 64*L*u
    omega
  have parity : Odd (N+1) := by unfold N;exact ⟨2*L*(u+L),by ring⟩
  have room := linear_room late
  have last : J+7=4*m+e := by unfold J;omega
  have same : input m u=N+1 := by unfold input N;rw [pow,add_comm u,add_comm 1]
  have step := walk late cost parity near.high (by omega : 4*m ≤ J+7) (by omega)
    (by omega) (by omega : J+7 ≤ N+1)
  have h : High (bottom z 7*reading m u e-upper (4*L*(u+L:ℚ)) (64*L*u) 7)
      (3*(m:ℤ)+8+e) := by
    rw [reading,same,add_comm 7,← last]
    have valid : reserve m 7=4*(m:ℤ)+4 := by norm_num [reserve]
    convert step.of_le (by omega : 3*(m:ℤ)+8+e ≤ reserve m 7) using 1
    unfold N
    change _ = _ - upper _ ((64*L*u:ℕ):ℚ) 7
    push_cast
    rfl
  have test := (replace_high h).trans (upper_iff (width_price late) u extra)
  rw [mul_scale (bottom_exact near),show 3*(m:ℤ)+8+e-(m+8)=↑(2*m+e:ℕ) by omega] at test
  rw [test,← Int.cast_natCast,high_int]
  exact_mod_cast Iff.rfl

end Stripes.Seven
