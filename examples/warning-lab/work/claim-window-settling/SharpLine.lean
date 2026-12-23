import Centre
namespace Window.Settling
open Window.K Window.Warning Window.Samples Window.Cover Window.Census Window.Block Finset

theorem remove_six (z : ℤ) (b : ℕ) :
    (2:ℤ)^b ∣ z ↔ (2:ℤ)^(b+1) ∣ 6*z := by
  rw [pow_succ',show 6*z=2*(z*(3:ℕ)) by push_cast;ring,
    mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0),odd_remove _ _ (by decide)]

theorem around_centre (n b : ℕ) (odd : Odd n) :
    ways n 3 ≡ ways (centre b) 3 [MOD 2^b] ↔ n ≡ centre b [MOD 2^(b/2+1)] := by
  let z := centre b
  have eq : 6*((ways n 3:ℤ)-ways z 3) =
      ((n:ℤ)-z)^2*((n+2*z:ℕ):ℤ) + ((n:ℤ)-z)*(curvature3 z:ℤ) := by
    rw [mul_sub,cubic,cubic]
    unfold curvature3
    push_cast
    ring
  have d : (2:ℤ)^(b+1) ∣ (curvature3 z : ℤ) := by
    exact_mod_cast (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show b+1≤b+3 by omega)) (centre_depth b))
  have od : Odd (n+2*z) := by rw [Nat.odd_iff,Nat.add_mul_mod_self_left];exact Nat.odd_iff.mp odd
  have rev (i j m : ℕ) : i ≡ j [MOD m] ↔ j ≡ i [MOD m] := ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  change ways n 3 ≡ ways z 3 [MOD 2^b] ↔ n ≡ z [MOD 2^(b/2+1)]
  rw [rev (ways n 3),rev n,Nat.modEq_iff_dvd,Nat.modEq_iff_dvd]
  push_cast
  rw [remove_six,eq,dvd_add_left (dvd_mul_of_dvd_right d _),odd_remove _ _ od,square_depth]

theorem quiet_three (b : ℕ) :
    quiet 3 b (signal b) = (range (2^(1+b))).filter fun x =>
      x%2^(b/2+1) = centre b%2^(b/2+1) := by
  ext n
  simp only [quiet,rows,mem_filter,mem_range,signal,along_exact,Nat.mod_mod]
  change (n < 2^(1+b) ∧ ways n 3%2^b = ways (centre b) 3%2^b) ∧
    Lift.response 2 n 3 % 2 ≠ 1 ↔ _
  rw [Lift.response,ite_eq_left (by decide : 2≤3),show 3-2=1 by rfl,one_count]
  constructor
  · rintro ⟨⟨lo,h⟩,e⟩
    exact ⟨lo,(around_centre n b (Nat.odd_iff.mpr (by omega))).mp h⟩
  · rintro ⟨lo,h⟩
    have t : n%2=centre b%2 :=
      Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (by omega : 1≤b/2+1)) h
    rw [Nat.odd_iff.mp (centre_odd _)] at t
    exact ⟨⟨lo,(around_centre n b (Nat.odd_iff.mpr t)).mpr h⟩,by omega⟩

theorem reaches_line (b : ℕ) (pos : 0<b) :
    (rows 3 b (signal b)).card = line 3 b := by
  rw [reserve _ _ _ (by decide) pos,line,quiet_three _,card_filter]
  congr 1
  conv => lhs; arg 1; arg 1; rw [show 1+b=(b/2+1)+((b+1)/2) by omega]
  exact class_size _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem never : ¬Fixed 3 signal := by
  apply (dichotomy (by decide) coherent).mpr
  exact fun _ h => (reaches_line _ h).ge

theorem always_open (b : ℕ) (pos : 0<b) : forest 3 b (signal b) = none := by
  cases e : forest 3 b (signal b) with
  | none => rfl
  | some c => exact (never (pass_fixed ⟨b,c,pos,e⟩)).elim

theorem optimal_price (b bits : ℕ) (pos : 0<b) :
    Given 3 b (signal b) bits ↔ (b+1)/2+1 ≤ bits := by
  rw [private_iff _ _ _ _ (by decide) pos,width_iff,now_exact,reaches_line _ pos,line,
    show 2^zeros ((3:ℕ).log2+1) 3=1 by decide]
  exact Nat.pow_lt_pow_iff_right (by decide : 1<2)

end Window.Settling
