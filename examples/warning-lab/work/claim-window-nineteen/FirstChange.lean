import Motion
namespace Window.Nineteen

/-- All tests up to and including the first nonzero digit give the same reply. -/
def Initial (d : ℕ) (w z : ℤ) :=
  ∀ r<d, (19:ℤ)^r∣z → w ≡ z [ZMOD (19:ℤ)^(r+1)]

variable {w z : ℤ} {d : ℕ}

theorem Initial.front (h : Initial (d+1) w z) : w ≡ z [ZMOD 19] := by
  simpa using h 0 (by omega) (by simp)

theorem Initial.drop (h : Initial (d+2) w z) (x : (361:ℤ)∣w) (y : (361:ℤ)∣z) :
    Initial d (w/361) (z/361) := by
  intro r l div
  have b : (19:ℤ)^(r+2)∣z := by
    have e := mul_dvd_mul (dvd_refl (361:ℤ)) div
    rw [Int.mul_ediv_cancel' y] at e
    rw [pow_add,mul_comm,show (19:ℤ)^2=361 by decide]
    exact e
  apply Int.ModEq.mul_left_cancel' (by decide : (361:ℤ)≠0)
  rw [Int.mul_ediv_cancel' x,Int.mul_ediv_cancel' y,
      show (361:ℤ)*19^(r+1)=19^(r+2+1) by ring]
  exact h (r+2) (by omega) b

theorem first_only (d : ℕ) {w z : ℤ} (h : Initial d w z) : square d w ↔ square d z := by
  induction d using Nat.twoStepInduction generalizing w z with
  | zero => exact iff_of_true (all_zero _) (all_zero _)
  | one =>
    have e := h.front
    rw [single,single,e.dvd_iff,show digit w=digit z from congrArg Int.toNat e]
  | more d ih _ =>
    have e := h.front
    by_cases y : (19:ℤ)∣z
    · have x := e.dvd_iff.mpr y
      have eq : w ≡ z [ZMOD 361] :=
        h 1 (by omega) (by simpa using y)
      rw [square_drop _ _ x,square_drop _ _ y,eq.dvd_iff]
      by_cases strong : (361:ℤ)∣z
      · rw [ih (h.drop (eq.dvd_iff.mpr strong) strong)]
      · simp [strong]
    · rw [unit_square (mt e.dvd_iff.mp y),unit_square y,
          show digit w=digit z from congrArg Int.toNat e]

theorem centered (j d : ℕ) :
    Initial d (addr d j) (2*((j:ℤ)-spine d)) := by
  intro r l dvd
  have big : 19^r∣2*((j:ℤ)-spine d).natAbs := by
    simpa only [Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide] using
      (Int.natCast_dvd.mp (by push_cast;exact dvd : (↑(19^r:ℕ):ℤ)∣2*((j:ℤ)-spine d)))
  have odd : Nat.Coprime (19^r) 2 := (by decide : Nat.Coprime 19 2).pow_left _
  have m : spine d ≡ j [MOD 19^r] := by
    rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
    exact odd.dvd_of_dvd_mul_left big
  simpa only [(chosen d).2,Nat.cast_zero,sub_zero] using adjacent_digit l m

theorem exponent_square (d j : ℕ) :
    Window.Growing.Attainable 16 (19^(d+2)) (phase j) ↔
    square d (2*((j:ℤ)-spine d)) := by
  rw [special_iff (phase18 _) d,and_iff_right (phase342 _),square_at]
  exact first_only d (centered j d)

end Window.Nineteen
