import Identity19

namespace Window.Nineteen
open Window.PrimeBand Window.Fold Window.Growing

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def signal (b : ℕ) := Q (left b)

theorem stable_Q : Stable Q := stable_value obstruction

theorem slope_Q : slopeAt (scale*32) obstruction ≡ 8 [ZMOD 19] := by decide +kernel

theorem five_checks :
    ∀ i : Fin 5, ¬ (31:ℤ)∣signal i.val := by decide +kernel

theorem no_zero (b : ℕ) : ¬(31:ℤ)∣signal b := by
  have e : 2^(b%5) ≡ 2^b [MOD 31] := same_cycle (by decide) (Nat.mod_modEq _ _)
  have c := Int.natCast_modEq_iff.mpr e
  push_cast at c
  have h : signal (b%5) ≡ signal b [ZMOD 31] :=
    stable_Q (c.mul_left (Window.Turn.norm 16))
  exact mt h.dvd_iff.mpr (five_checks ⟨_,Nat.mod_lt b (by decide)⟩)

theorem signal_ne (b : ℕ) : signal b≠0 :=
  fun h => no_zero b (by rw [h];exact dvd_zero _)

theorem pivot_zero (d : ℕ) : (19:ℤ)^(d+2)∣Q (input (curve.pivot d)) := by
  let t := curve.pivot (d+2)
  have slope : (19:ℤ)^(d+2)∣curve.slope t := Int.modEq_zero_iff_dvd.mp (curve.center _)
  have dv : (19:ℤ)^(d+2)∣2*Q (input t) := by
    rw [identity]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right slope _) _
  have m : 19^(d+2)∣2*(Q (input t)).natAbs := by
    simpa only [Int.natAbs_mul,show (2:ℤ).natAbs=2 by decide] using
      (Int.natCast_dvd.mp (by push_cast;exact dv : (↑(19^(d+2):ℕ):ℤ)∣2*Q (input t)))
  have odd : Nat.Coprime (19^(d+2)) 2 := (by decide : Nat.Coprime 19 2).pow_left _
  have a := Int.natCast_dvd.mpr (odd.dvd_of_dvd_mul_left m)
  push_cast at a
  have same : input t ≡ input (curve.pivot d) [ZMOD (19:ℤ)^(d+2)] :=
    (unscale d _ _).mpr (curve.stable (curve.consistent (Nat.le_add_right d 2)))
  exact (stable_Q same).dvd_iff.mp a

theorem center_zero (d : ℕ) : (19:ℤ)^(d+2)∣signal (corner d) := by
  have e : input (curve.pivot d) ≡ left (corner d) [ZMOD (19:ℤ)^(d+2)] := by
    rw [corner,unpack (phase342 _),input,unscale]
    exact at_spine d
  exact (stable_Q e).dvd_iff.mp (pivot_zero d)

theorem never_stays (b : ℕ) : ¬ ∀ d, b ≡ corner d [MOD period d] := by
  intro h
  let d := (signal b).natAbs.log2
  have eq := (cycle_left (d+1) _ _).mpr (h d)
  have dv := (stable_Q eq).dvd_iff.mpr (center_zero d)
  have div : 19^(d+2)∣(signal b).natAbs := Int.natCast_dvd.mp (by push_cast;exact dv)
  have pos := Int.natAbs_pos.mpr (signal_ne b)
  have up := Nat.le_of_dvd pos div
  have hi := (Nat.le_log2 pos.ne').mpr
    ((Nat.pow_le_pow_left (by decide : 2≤19) (d+2)).trans up)
  unfold d at hi
  omega

end Window.Nineteen
