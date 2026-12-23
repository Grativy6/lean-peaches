import FourthInput
import NoFourth

noncomputable section
namespace Stripes.Seven
open Center SquareTest Slide
open Moments (mul_scale high_int replace_high)

variable {l u m : ℕ}

theorem refined_eq (l u : ℕ) : refined l u = (charge l u:ℚ) := by
  rw [refined,line,charge]
  push_cast
  rw [quartic]
  push_cast
  ring

theorem precision_room (late : 28 ≤ m) : 5*m+12 < 2^m := by
  induction m,late using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [pow_succ];omega

theorem incompatible (late : 28 ≤ m) (odd : Odd u) (small : 15*u < unitWidth m) :
    ¬High (refined (unitWidth m) u) (↑(2*m+12:ℕ)) := by
  intro cost
  have div : (65536:ℤ) ∣ (unitWidth m:ℤ) := by
    unfold unitWidth
    push_cast
    exact pow_dvd_pow 2 (show 16 ≤ m-2 by omega)
  have big : 65536 ≤ (unitWidth m:ℤ) := by
    have hi : 2^16 ≤ unitWidth m := Nat.pow_le_pow_right (by decide)
      (show 16 ≤ m-2 by omega)
    exact_mod_cast hi
  have pos : 0 < u := by obtain ⟨r,eq⟩ := odd;omega
  rw [refined_eq,high_int] at cost
  apply no_fourth big div (by exact_mod_cast pos : 0 < (u:ℤ)) (by exact_mod_cast small)
  have eq : (unitWidth m:ℤ)^2*65536 = 2^(2*m+12) := by
    rw [unitWidth,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,show (65536:ℤ)=2^16 by decide,
      ← pow_add,show (m-2)*2+16=2*m+12 by omega]
  rwa [eq]

/-- At the seventh sample a proposed address with the required size
    always fails the 3m+12 test. This statement has no upper cutoff on m. -/
theorem always_fails (late : 28 ≤ m) (odd : Odd u) (short : 15*u < unitWidth m) :
    ¬High (reading m u (m+12)) (↑(3*m+12:ℕ)) := by
  let L := unitWidth m
  let z := jump m u
  let N := 4*L*(u+L)
  let J := 5*m+5
  have pow : 4*L=2^m := four_width late
  have cost : 2^m ∣ N := by unfold N;rw [pow];exact dvd_mul_right _ _
  have positive : 0<u := by obtain ⟨d,eq⟩ := odd;omega
  have live : 2^m ≤ N := by unfold N;rw [pow];exact Nat.le_mul_of_pos_right _ (by omega)
  have near : Exact (z:ℚ) ((m:ℤ)+4) := jump_price late odd
  have big : 2^m ≤ z := by
    have := Nat.le_mul_of_pos_right (64*L) positive
    change 2^m ≤ 64*L*u
    omega
  have parity : Odd (N+1) := by unfold N;exact ⟨2*L*(u+L),by ring⟩
  have room := precision_room late
  have off : 5*m ≤ J := by unfold J;omega
  have last : J+7=4*m+(m+12) := by unfold J;omega
  have same : input m u=N+1 := by unfold input N;rw [pow,add_comm u,add_comm 1]
  have nval : (N:ℚ)=4*L*(u+L:ℚ) := by unfold N;push_cast;rfl
  have zval : (z:ℚ)=64*L*u := by change ((64*L*u:ℕ):ℚ)=_;push_cast;rfl
  have move := fourth_price late (width_price late) nval zval cost near.high (by omega)
    parity off (by omega) (by omega) (by omega)
  have scale : Exact (4096*(unitWidth m:ℚ)^2) (2*(m:ℤ)+8) := by
    convert (exact_two 12).mul (width_price late).sq using 1
    · norm_num
    · omega
  have test := replace_high move
  rw [mul_scale (bottom_exact near),mul_scale scale,
    show 4*(m:ℤ)+20-(m+8)=↑(3*m+12:ℕ) by omega,
    show 4*(m:ℤ)+20-(2*m+8)=↑(2*m+12:ℕ) by omega] at test
  rw [reading,add_comm 7,same,← last]
  exact mt test.mp (incompatible late odd short)

end Stripes.Seven
