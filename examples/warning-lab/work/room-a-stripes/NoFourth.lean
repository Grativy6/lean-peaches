import SevenPrice

/- The numerator divided by L² is small as an ordinary integer.
   The fourth-order correction forces an incompatible residue. -/
namespace Stripes.Seven

variable {l u j : ℤ}

def quartic (l u : ℤ) := tail7 l u - 10944000*u^4
def charge (l u : ℤ) :=
  15+449*u^2+l*u*(2684+35126*u^2)+l^2*quartic l u
def numerator (l u : ℤ) := 449*(15+449*u^2)+678226*l*u

theorem factor_square (hit : l^2*65536 ∣ charge l u) :
    l ∣ 15+449*u^2 ∧ l^2 ∣ numerator l u := by
  have raw := dvd_trans (dvd_mul_right (l^2) 65536) hit
  obtain ⟨v,eq⟩ := raw
  have low : l ∣ 15+449*u^2 := by
    refine ⟨l*v-u*(2684+35126*u^2)-l*quartic l u,?_⟩
    unfold charge at eq
    linear_combination eq
  refine ⟨low,?_⟩
  obtain ⟨z,ez⟩ := low
  refine ⟨449*v-35126*u*z-449*quartic l u,?_⟩
  unfold charge at eq
  unfold numerator
  linear_combination 449*eq-35126*l*u*ez

theorem quotient_condition (positive : 0<l) (hit : l^2*65536 ∣ charge l u)
    (eq : numerator l u=l^2*j) :
    65536 ∣ (449+35126*l*u)*j+449^2*quartic l u-678226*35126*u^2 := by
  have both := dvd_mul_of_dvd_right hit (449^2)
  have turn : 449^2*charge l u =
      l^2*((449+35126*l*u)*j+449^2*quartic l u-678226*35126*u^2) := by
    unfold numerator at eq
    unfold charge
    linear_combination (449+35126*l*u)*eq
  rw [turn,mul_dvd_mul_iff_left (by positivity : l^2 ≠ 0)] at both
  exact both

theorem offset_residue (div : 65536 ∣ l) (sq : l ∣ 15+449*u^2) :
    u^2 ≡ 10801 [ZMOD 65536] := by
  have part := dvd_trans div sq
  have scaled := dvd_mul_of_dvd_left part (3649:ℤ)
  apply Int.modEq_iff_dvd.mpr
  convert dvd_sub (dvd_mul_right (65536:ℤ) (1+25*u^2)) scaled using 1
  ring

theorem quartic_residue (div : 65536 ∣ l) (square : u^2 ≡ 10801 [ZMOD 65536]) :
    quartic l u ≡ 35709 [ZMOD 65536] := by
  have z := Int.modEq_zero_iff_dvd.mpr div
  have tail : tail7 l u ≡ tail7 0 u [ZMOD 65536] := by unfold tail7;gcongr
  have fourth : u^4 ≡ 10801^2 [ZMOD 65536] := by
    simpa only [← pow_mul] using square.pow 2
  have eq : tail7 0 u = -77+161754*u^2+104570640*u^4 := by simp [tail7]
  rw [quartic]
  have initial := tail.sub (Int.ModEq.refl (n:=65536) (10944000*u^4))
  rw [eq] at initial
  apply initial.trans
  apply Int.ModEq.trans (b:=-77+161754*10801+104570640*10801^2-10944000*10801^2)
  · gcongr
  · decide

theorem forced_residue (div : 65536 ∣ l) (sq : l ∣ 15+449*u^2)
    (test : 65536 ∣ (449+35126*l*u)*j+449^2*quartic l u-678226*35126*u^2) :
    j ≡ 54351 [ZMOD 65536] := by
  have low := Int.modEq_zero_iff_dvd.mpr div
  have one := offset_residue div sq
  have two := quartic_residue div one
  have combined : (449+35126*l*u)*j+449^2*quartic l u-678226*35126*u^2 ≡
      (449+35126*0*u)*j+449^2*35709-678226*35126*10801 [ZMOD 65536] := by gcongr
  have h := combined.symm.trans (Int.modEq_zero_iff_dvd.mpr test)
  have goal : 449*j ≡ 449*54351 [ZMOD 65536] := by
    simp only [mul_zero,zero_mul,add_zero] at h
    have step := h.add (Int.ModEq.refl (n:=65536) (678226*35126*10801-449^2*35709))
    rw [show 449*j+449^2*35709-678226*35126*10801+(678226*35126*10801-449^2*35709)
        =449*j by ring] at step
    exact step.trans (by decide)
  apply Int.modEq_iff_dvd.mpr
  rw [Int.modEq_iff_dvd,← mul_sub] at goal
  exact (OrderTwo.unit (by decide : ¬(2:ℤ) ∣ 449)).cancel_lower (f:=16)
    (by norm_num;exact goal)

theorem quotient_bounds (large : 65536 ≤ l) (pos : 0<u) (short : 15*u < l)
    (eq : numerator l u=l^2*j) : 0<j ∧ j≤46111 := by
  have positive : 0<l := by omega
  unfold numerator at eq
  have low : 0<l^2*j := by rw [← eq];positivity
  have first := mul_lt_mul_of_pos_right short pos
  have second := mul_lt_mul_of_pos_right short positive
  have reserve : 65536 ≤ l^2 := by nlinarith
  have top : l^2*j < l^2*46112 := by
    nlinarith only [eq,first,second,reserve,large,mul_le_mul_of_nonneg_left large positive.le]
  exact ⟨pos_of_mul_pos_right low (by positivity),by
    have := lt_of_mul_lt_mul_left top (by positivity : 0 ≤ l^2);omega⟩

theorem no_fourth (large : 65536 ≤ l) (div : 65536 ∣ l)
    (pos : 0<u) (short : 15*u < l) : ¬l^2*65536 ∣ charge l u := by
  intro test
  obtain ⟨first,j,eq⟩ := factor_square test
  obtain ⟨low,hi⟩ := quotient_bounds large pos short eq
  have final := forced_residue div first (quotient_condition (by omega) test eq)
  rw [Int.modEq_iff_dvd] at final
  omega

end Stripes.Seven
