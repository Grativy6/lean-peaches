import Differentials

namespace Window.FixedPair

-- At the address (2,6) the two rows of the derivative matrix reduce
-- to (4,10) and (11,8). The determinant reduces to 7 modulo 17.
theorem matrix :
    firstD 2 6 den ≡ 4 [ZMOD 17] ∧ secondD 2 6 den ≡ 10 [ZMOD 17] ∧
    firstD 2 6 num ≡ 11 [ZMOD 17] ∧ secondD 2 6 num ≡ 8 [ZMOD 17] := by
  decide +kernel

variable {x y a b q u v : ℤ} {j : ℕ}

theorem fixed_linear (hx : x ≡ 2 [ZMOD 17]) (hy : y ≡ 6 [ZMOD 17])
    (ha : a ≡ 2 [ZMOD 17]) (hb : b ≡ 6 [ZMOD 17])
    (du : q∣a-x) (dv : q∣b-y)
    {ts : Terms} (e : atPair x y ts ≡ atPair a b ts [ZMOD q*17])
    (r : firstD 2 6 ts ≡ u [ZMOD 17]) (s : secondD 2 6 ts ≡ v [ZMOD 17]) :
    (a-x)*u + (b-y)*v ≡ 0 [ZMOD q*17] := by
  have fx : Apart 17 q (a-x) (b-y) x a 2 1 0 := ⟨hx,ha,by simp [Int.ModEq]⟩
  have fy : Apart 17 q (a-x) (b-y) y b 6 0 1 := ⟨hy,hb,by simp [Int.ModEq]⟩
  have z := (increment fx fy du dv ts).change
  have l := (unchanged (w:=1) du r).add (unchanged (w:=1) dv s)
  simp only [mul_one] at l
  have go := e.symm.sub_right (atPair x y ts)
  rw [sub_self] at go
  exact l.symm.trans (z.symm.trans go)

theorem two_rows (du : q∣u) (dv : q∣v)
    (a : u*4+v*10 ≡ 0 [ZMOD q*17]) (b : u*11+v*8 ≡ 0 [ZMOD q*17]) :
    q*17∣u ∧ q*17∣v := by
  have l : q*17∣u*4+v*10 := a.symm.dvd_iff.mp (dvd_zero _)
  have r : q*17∣u*11+v*8 := b.symm.dvd_iff.mp (dvd_zero _)
  have k := mul_dvd_mul du (dvd_refl 17)
  have t := mul_dvd_mul dv (dvd_refl 17)
  constructor
  · have h := dvd_sub (dvd_add (dvd_mul_of_dvd_right l 6) r)
      (dvd_add (dvd_mul_of_dvd_left k 2) (dvd_mul_of_dvd_left t 4))
    convert h using 1
    ring
  · have h := dvd_add (dvd_sub (dvd_mul_of_dvd_right r 3) (dvd_mul_of_dvd_right l 4))
      (dvd_sub t k)
    convert h using 1
    ring

theorem local_injective (hx : x ≡ 2 [ZMOD 17]) (hy : y ≡ 6 [ZMOD 17])
    (ha : a ≡ 2 [ZMOD 17]) (hb : b ≡ 6 [ZMOD 17])
    (eq : atPair x y den ≡ atPair a b den [ZMOD (17:ℤ)^j])
    (ee : atPair x y num ≡ atPair a b num [ZMOD (17:ℤ)^j]) :
    x ≡ a [ZMOD (17:ℤ)^j] ∧ y ≡ b [ZMOD (17:ℤ)^j] := by
  induction j with
  | zero => simp [Int.ModEq]
  | succ j ih =>
    have drop := pow_dvd_pow (17:ℤ) (Nat.le_succ j)
    obtain ⟨l,r⟩ := ih (eq.of_dvd drop) (ee.of_dvd drop)
    rw [Int.modEq_iff_dvd] at l r
    rw [pow_succ] at eq ee ⊢
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
    have c := fixed_linear hx hy ha hb l r eq matrix.1 matrix.2.1
    have d := fixed_linear hx hy ha hb l r ee matrix.2.2.1 matrix.2.2.2
    exact two_rows l r c d

end Window.FixedPair
