import EvenBounds

noncomputable section
namespace Stripes.Left
open Center Slide SquareTest Seven
open Moments (mul_scale high_int)

variable {i h m u d n z : ℕ} {v : ℤ}

theorem precision_large (late : 28 ≤ m) : 10*m+20 < 2^m := by
  induction m,late using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ];omega

theorem price_lift (late : 28 ≤ m) (size : h ≤ 11)
    (pay : 2^m ∣ n) (odd : Odd (n+1)) (near : High (z:ℚ) ((m:ℤ)+4))
    (top : n ≤ 2^(2*m)) (width : 2^m ≤ z) (low : 5 ≤ i) (hi : i ≤ 7)
    (denom : High (bottom z i) ((m:ℤ)+h))
    (gain1 : High (gain n z i) 1)
    (power : High (gain n z i * drift n z i) ((m:ℤ)+h))
    (bill : 21*starter n z i=2^(h+2)*(unitWidth m:ℚ)^2*(v:ℚ))
    (old : 4 ≤ d) (seed : Frequency.Seed n (z+i) d) :
    (unitWidth m:ℤ)^2*65536 ∣ v := by
  let J := 5*m+5
  have inner := (Frequency.seed_small seed).1
  have room := precision_room late
  have span : 5*m ≤ J := by unfold J;omega
  have above : J < z := by unfold J;omega
  have clear : J+i ≤ n := by omega
  have ceiling := (Nat.log_mono_right top).trans (Nat.log_pow (by decide) (2*m)).le
  have log := (Nat.log_mono_right inner).trans ceiling
  have twice : 2*(5*m+10) ≤ z+i := by
    have large := precision_large late
    omega
  have more : High (shortMoment n (z+i) (J+i)) (↑(3*m+10:ℕ)) := by
    apply Slide.truncate (by omega) inner ceiling (by omega)
    exact (Seeds.seed_precision old seed).of_le (by omega)
  have input := ((nat_high n).add one_exact.high).mul (denom.mul more)
  have proof := Stripes.Left.compare late pay odd near span above clear (by omega : J<2^m)
    (by omega : 4*(m:ℤ)+10+h ≤ 4*m+21) gain1 (power.of_le (by omega))
  have part := proof.sub (input.of_le (by omega))
  rw [add_sub_cancel_left] at part
  have result := (show High (21:ℚ) 0 by simpa using nat_high 21).mul part
  rw [bill,mul_scale ((exact_two (h+2)).mul (width_price late).sq)] at result
  have paid := high_int.mp (result.of_le (by omega :
    (↑(2*m+12:ℕ):ℤ) ≤ 0+(4*m+10+h)-((↑(h+2:ℕ):ℤ)+2*(m-2))))
  rw [unitWidth,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,show (65536:ℤ)=2^16 by decide,
    ← pow_add,show (m-2)*2+16=2*m+12 by omega]
  exact paid

theorem broad_input (late : 28 ≤ m) (short : u < unitWidth m) :
    let k := 4*unitWidth m*(u+unitWidth m)
    2^m ∣ k ∧ Odd (k+1) ∧ k ≤ 2^(2*m) ∧
    65536 ≤ (unitWidth m:ℤ) ∧ 65536 ∣ (unitWidth m:ℤ) := by
  dsimp only
  have pow := four_width late
  have big : (65536:ℕ) ≤ unitWidth m :=
    Nat.pow_le_pow_right (by decide : 0<2) (show 16 ≤ m-2 by omega)
  have div : (65536:ℕ) ∣ unitWidth m := pow_dvd_pow 2 (show 16 ≤ m-2 by omega)
  refine ⟨by rw [pow];exact dvd_mul_right _ _,⟨2*unitWidth m*(u+unitWidth m),by ring⟩,
    ?_,by exact_mod_cast big,by exact_mod_cast div⟩
  rw [pow,show 2*m=m+m by omega,pow_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem jump_price_even (m : ℕ) (positive : 0 < u) (i : ℕ) :
    2^m ≤ 2^(m+i)*u ∧ High ((2^(m+i)*u:ℕ):ℚ) ((m:ℤ)+i) := by
  have high := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right m i)
  refine ⟨high.trans (Nat.le_mul_of_pos_right _ positive),?_⟩
  simpa only [Nat.cast_add] using power_div (show 2^(m+i) ∣ 2^(m+i)*u from dvd_mul_right _ _)

theorem no_five_seed (late : 28 ≤ m) (positive : 0 < u) (short : 31*u < unitWidth m)
    (old : 4 ≤ d) : ¬ Frequency.Seed (2^m*(unitWidth m+u)) (2^(m+5)*u+5) d := by
  intro seed
  obtain ⟨pay,odd,top,big,div⟩ := broad_input late (by omega : u < unitWidth m)
  obtain ⟨width,price⟩ := jump_price_even m positive 5
  have near := price.of_le (by omega : (m:ℤ)+4 ≤ (m:ℤ)+↑(5:ℕ))
  obtain ⟨gain1,power⟩ := five_move late pay near
  have bill := poly_five (unitWidth m) u
  have move : 128*unitWidth m=2^(m+5) := by
    rw [unitWidth,show (128:ℕ)=2^7 by decide,← pow_add,show 7+(m-2)=m+5 by omega]
  rw [move] at bill
  rw [← four_width late,add_comm (unitWidth m)] at seed
  have impossible := no_five big ⟨m-2,by unfold unitWidth;push_cast;rfl⟩ div
    (by exact_mod_cast positive : 0 < (u:ℤ)) (by exact_mod_cast short)
  exact impossible (price_lift late (by decide : 8 ≤ 11) pay odd near top width (by decide)
    (by decide) (five_bottom late price) gain1 power (by convert bill using 1;norm_num) old seed)

theorem no_seven_seed (late : 28 ≤ m) (positive : 0 < u) (short : 127*u < unitWidth m)
    (old : 4 ≤ d) : ¬ Frequency.Seed (2^m*(unitWidth m+u)) (2^(m+7)*u+7) d := by
  intro seed
  obtain ⟨pay,odd,top,big,div⟩ := broad_input late (by omega : u < unitWidth m)
  obtain ⟨width,price⟩ := jump_price_even m positive 7
  have near := price.of_le (by omega : (m:ℤ)+4 ≤ (m:ℤ)+↑(7:ℕ))
  obtain ⟨gain1,power⟩ := seven_move late pay near
  have bill := poly_seven (unitWidth m) u
  have move : 512*unitWidth m=2^(m+7) := by
    rw [unitWidth,show (512:ℕ)=2^9 by decide,← pow_add,show 9+(m-2)=m+7 by omega]
  rw [move] at bill
  rw [← four_width late,add_comm (unitWidth m)] at seed
  have impossible := no_seven big ⟨m-2,by unfold unitWidth;push_cast;rfl⟩ div
    (by exact_mod_cast positive : 0 < (u:ℤ)) (by exact_mod_cast short)
  exact impossible (price_lift late (by decide : 11 ≤ 11) pay odd near top width (by decide)
    (by decide) (seven_bottom late price) gain1 power (by convert bill using 1;norm_num) old seed)

end Stripes.Left
