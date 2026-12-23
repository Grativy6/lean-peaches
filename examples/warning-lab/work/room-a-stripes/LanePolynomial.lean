import LaneCarry

noncomputable section
namespace Stripes.Lanes
open Polynomial

variable {i a j k n q v B M z y u p b : ℕ} {x w : ℤ} {P Q : ℤ[X]}

theorem take_mod (t M : ℕ) : ((↑(t%M:ℕ)):ℤ) ≡ ↑t [ZMOD (M:ℤ)] := by
  rw [Int.natCast_modEq_iff,Nat.ModEq,Nat.mod_mod]

theorem change_ok (fits : j ≤ a+M) :
    (change a j M:ℤ) ≡ (a:ℤ)-j [ZMOD (M:ℤ)] := by
  apply (take_mod _ _).trans
  rw [Nat.cast_sub fits,Nat.cast_add,Int.modEq_iff_dvd]
  convert dvd_neg.mpr (dvd_refl (M:ℤ)) using 1
  ring

theorem weight_small (j b : ℕ) (live : 0<M) : weight j b M < M := by
  unfold weight
  dsimp only
  split <;> exact Nat.mod_lt _ live

theorem weight_ok (k j : ℕ) (live : 0<M) :
    (weight j (k.choose j) M:ℤ) ≡ Stripes.w k j [ZMOD (M:ℤ)] := by
  have raw := take_mod (2^j*k.choose j) M
  unfold weight Stripes.w
  dsimp only
  split
  · rename_i even
    rw [(show Even j from even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero even)).neg_pow]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using raw
  rename_i odd
  have left : Odd j := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd,Nat.dvd_iff_mod_eq_zero];exact odd
  rw [left.neg_pow,neg_mul]
  apply (take_mod _ _).trans
  rw [Nat.cast_sub (Nat.mod_lt _ live).le]
  have zero : (M:ℤ) ≡ 0 [ZMOD (M:ℤ)] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,zero_sub] using zero.sub raw

structure Holds (B M n p : ℕ) (P : ℤ[X]) : Prop where
  tight : Fits B M n p
  reads : ∀ i<n, (slot B p i:ℤ) ≡ P.coeff i [ZMOD (M:ℤ)]

theorem holds_mask (wide : 0<q) (le : v≤q)
    (good : ∀ i<n, (slot (2^q) p i:ℤ) ≡ P.coeff i [ZMOD (↑(2^v:ℕ):ℤ)]) :
    Holds (2^q) (2^v) n (p &&& bits q v n) P :=
  ⟨mask_fits wide le n p,fun i h => (read_mod wide le h p).trans (good i h)⟩

theorem combine (size : 3*M*M<B) (first : z<M) (second : y<M) (last : u<M)
    (parts : Holds B M n p P) (base : Holds B M n b Q)
    (hx : (z:ℤ) ≡ x [ZMOD (M:ℤ)]) (hw : (u:ℤ) ≡ w [ZMOD (M:ℤ)])
    (i : ℕ) (low : i < n) :
    (slot B ((z+B*y)*p+u*b) i:ℤ) ≡
      ((C x+C (y:ℤ)*X)*P+C w*Q).coeff i [ZMOD (M:ℤ)] := by
  have step := separate size first second last parts.tight base.tight (Nat.zero_le _) low
  rw [Nat.add_zero] at step
  rw [step,add_mul,mul_assoc,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul]
  have ordinary := (hx.mul (parts.reads i low)).add (hw.mul (base.reads i low))
  cases i with
  | zero =>
    rw [ite_eq_left rfl,Nat.add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      coeff_X_mul_zero,mul_zero,add_zero]
    exact ordinary
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,coeff_X_mul]
    push_cast
    rw [add_right_comm (_*P.coeff _)]
    exact ordinary.add ((parts.reads i (by omega)).mul_left _)

end Stripes.Lanes
