import QuotientTen

noncomputable section
namespace Tenth
open Stripes Center Seven SquareTest Slide Finset
open Stripes.Moments (mul_scale high_int replace_high)
variable {m u J : ℕ}

def cutoff (m : ℕ) := 2*m+5+2*Nat.log 2 (5*m+7)

theorem polynomial (late : 28 ≤ m) (odd : Odd u) (short : 15*u < unitWidth m) :
    ¬High (refined (unitWidth m) u) (↑(2*m+6:ℕ)) := by
  intro h
  have pos : 0 < u := by obtain ⟨_,_⟩ := odd;omega
  rw [refined_eq,high_int] at h
  apply no_charge (by omega : 16 ≤ m-2) pos short
  rw [← pow_mul,show (1024:ℤ) = 2^10 by decide,← pow_add,
      show (m-2)*2+10=2*m+6 by omega]
  exact h

/-- Use the shorter end of the interval allowed by fourth_price,
    and compare the two readings only through order 3m+6. -/
theorem middle (late : 28 ≤ m) (odd : Odd u) (short : 15*u < unitWidth m) :
    ¬High (shortMoment (input m u) (7+jump m u) (5*m+7)) (↑(3*m+6:ℕ)) := by
  let L := unitWidth m
  let z := jump m u
  let N := 4*L*(u+L)
  have link : 4*L=2^m := four_width late
  have pay : 2^m ∣ N := by unfold N;rw [link];exact dvd_mul_right _ _
  have pos : 0<u := by obtain ⟨_,_⟩ := odd;omega
  have live : 2^m ≤ N := by
    unfold N;rw [link];exact Nat.le_mul_of_pos_right _ (by omega)
  have near : Exact (z:ℚ) ((m:ℤ)+4) := jump_price late odd
  have big : 2^m ≤ z := by
    have v := Nat.le_mul_of_pos_right (64*L) pos
    change 2^m ≤ 64*L*u
    omega
  have parity : Odd (N+1) := by unfold N;exact ⟨2*L*(u+L),by ring⟩
  have room := precision_room late
  have same : input m u=N+1 := by unfold input N;rw [link,add_comm u,add_comm 1]
  have nval : (N:ℚ)=4*L*(u+L:ℚ) := by unfold N;push_cast;rfl
  have zval : (z:ℚ)=64*L*u := by change ((64*L*u:ℕ):ℚ)=_;push_cast;rfl
  have moved := fourth_price late (width_price late) nval zval pay near.high (by omega)
    parity (le_refl (5*m)) (by omega) (by omega) (by omega)
  have scale : Exact (4096*(unitWidth m:ℚ)^2) (2*(m:ℤ)+8) := by
    convert (exact_two 12).mul (width_price late).sq using 1
    · norm_num
    · omega
  have test := replace_high (moved.of_le (by omega : 4*(m:ℤ)+14 ≤ 4*(m:ℤ)+20))
  rw [mul_scale (bottom_exact near),mul_scale scale,
    show 4*(m:ℤ)+14-(m+8)=↑(3*m+6:ℕ) by omega,
    show 4*(m:ℤ)+14-(2*m+8)=↑(2*m+6:ℕ) by omega] at test
  rw [add_comm 7,same]
  exact mt test.mp (polynomial late odd short)

theorem short_bound (late : 28 ≤ m) : cutoff m < 5*m+7 := by
  have small := Nat.log_lt_of_lt_pow (b:=2) (x:=m)
    (by omega : 5*m+7 ≠ 0) (by have := precision_room late;omega)
  unfold cutoff
  omega

/-- Omitted terms cost logarithmic precision twice. Subtracting 7
    makes the remaining large part of the address divisible by 2^(m+4). -/
theorem drop_tail (late : 28 ≤ m) (odd : Odd u) 
    (enough : cutoff m ≤ J) (within : J ≤ 5*m+7) :
    High (shortMoment (input m u) (7+jump m u) (5*m+7) -
        shortMoment (input m u) (7+jump m u) J) (↑(3*m+6:ℕ)) := by
  let k := input m u
  let a := 7+jump m u
  have high := jump_price late odd
  have old : 1 ≤ k := by unfold k input;omega
  have paid : 2^m ∣ k-1 := by simp [k,input]
  have small := Nat.log_lt_of_lt_pow (b:=2) (x:=m)
    (by omega : 5*m+7 ≠ 0) (by have := precision_room late;omega)
  have cover : range (J+1) ⊆ range (5*m+7+1) := range_mono (by omega)
  have rest : High (∑ j ∈ range (5*m+7+1) \ range (J+1), (w k j:ℚ)/((a:ℚ)-j))
      (↑(3*m+6:ℕ)) := by
    apply High.sum
    intro j mem
    obtain ⟨inside,after⟩ := mem_sdiff.mp mem
    rw [mem_range] at inside after
    unfold cutoff at enough
    have g := Nat.log_mono_right (b:=2) (show j ≤ 5*m+7 by omega)
    obtain ⟨p,low,den⟩ := natural_difference (by omega : (7:ℕ) ≠ j)
    rw [max_eq_right (by omega : 7 ≤ j)] at low
    have exact_d : Exact ((a:ℚ)-j) (p:ℤ) := by
      have t := den.add (high.high.of_le (by omega : (p:ℤ)+1 ≤ (m:ℤ)+4))
      convert t using 1
      unfold a;push_cast;ring
    have price := weight_diff old paid j
    have none : w 1 j = 0 := by rw [w,Nat.choose_eq_zero_of_lt (by omega)];simp
    rw [none,Int.cast_zero,sub_zero] at price
    exact (price.div exact_d).of_le (by omega)
  rw [sum_sdiff_eq_sub cover] at rest
  exact rest

theorem shorter (late : 28 ≤ m) (odd : Odd u) (short : 15*u < unitWidth m)
    (enough : cutoff m ≤ J) (within : J ≤ 5*m+7) :
    ¬High (shortMoment (input m u) (7+jump m u) J) (↑(3*m+6:ℕ)) := by
  intro h
  have rest := drop_tail late odd enough within
  exact middle late odd short (by simpa only [sub_add_cancel] using rest.add h)

end Tenth
