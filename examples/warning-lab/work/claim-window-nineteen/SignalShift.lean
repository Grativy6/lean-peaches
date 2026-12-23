import Nonzero19

namespace Window.Nineteen
open Window.Fold Window.PrimeBand

variable {x y w : ℤ} {d r : ℕ}

theorem anchor (d : ℕ) : input (curve.pivot d) ≡ scale*32 [ZMOD 19] := by
  rw [input,Int.modEq_iff_dvd]
  simp only [sub_add_cancel_left,dvd_neg]
  exact dvd_mul_of_dvd_left (by decide) _

theorem Q_shift (r : ℕ) (pos : 0<r) (start : y ≡ scale*32 [ZMOD 19])
    (near : x ≡ y [ZMOD (19:ℤ)^r]) :
    Q x ≡ Q y + 8*(x-y) [ZMOD (19:ℤ)^(r+1)] := by
  have slope := (stable_slope obstruction start).trans slope_Q
  have sub := Int.modEq_iff_dvd.mp near.symm
  have da := mul_dvd_mul (Int.modEq_iff_dvd.mp slope) sub
  have db : (19:ℤ)*19^r∣rest y (x-y) obstruction*(x-y)^2 := by
    rw [sq]
    exact dvd_mul_of_dvd_right
      (mul_dvd_mul (dvd_trans (dvd_pow_self _ pos.ne') sub) sub) _
  have f := expand obstruction y (x-y)
  rw [add_sub_cancel] at f
  rw [Q,Q,f,pow_succ',Int.modEq_iff_dvd]
  convert Int.dvd_sub da db using 1
  ring

theorem strip_nine (d : ℕ) (u : ℤ) (h : (19:ℤ)^d ∣ 9*u) : (19:ℤ)^d ∣ u := by
  have m : 19^d∣9*u.natAbs := by
    simpa only [Int.natAbs_mul,show (9:ℤ).natAbs=9 by decide] using
      (Int.natCast_dvd.mp (by push_cast;exact h : (↑(19^d:ℕ):ℤ)∣9*u))
  have unit : Nat.Coprime (19^d) 9 := (by decide : Nat.Coprime 19 9).pow_left _
  have a := Int.natCast_dvd.mpr (unit.dvd_of_dvd_mul_left m)
  push_cast at a
  exact a

theorem normalized (d : ℕ) (x u : ℤ)
    (e : x ≡ input (curve.pivot d) + 13*(361*u) [ZMOD (19:ℤ)^(d+2)]) :
    Initial (d+2) (Q x) (9*(361*u)) := by
  let y := input (curve.pivot d)
  intro r l dv
  have su := strip_nine r _ dv
  have a : x ≡ y+13*(361*u) [ZMOD (19:ℤ)^(r+1)] :=
    e.of_dvd (pow_dvd_pow _ l)
  have z : Q y ≡ 0 [ZMOD (19:ℤ)^(r+1)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ l) (pivot_zero d))
  have move : x-y ≡ 13*(361*u) [ZMOD (19:ℤ)^(r+1)] := by
    simpa only [add_sub_cancel_left] using a.sub_right y
  have center : y ≡ scale*32 [ZMOD 19] := anchor d
  by_cases bot : r=0
  · subst r
    have base : 19∣361*u := dvd_mul_of_dvd_left (by decide) _
    have q := move.dvd_iff.mpr (dvd_mul_of_dvd_right base (13:ℤ))
    have close : x ≡ y [ZMOD (19:ℤ)^(0+1)] := (Int.modEq_iff_dvd.mpr q).symm
    exact ((stable_Q close).trans z).trans (Int.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right base (9:ℤ))).symm
  have close : x ≡ y [ZMOD (19:ℤ)^r] := by
    have hi := move.of_dvd (pow_dvd_pow _ (Nat.le_succ r))
    exact (Int.modEq_iff_dvd.mpr (hi.dvd_iff.mpr (dvd_mul_of_dvd_right su _))).symm
  apply (Q_shift _ (by omega) center close).trans
  apply (z.add (move.mul_left 8)).trans
  rw [Int.modEq_iff_dvd,pow_succ']
  convert dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl (19:ℤ)) su) (-5:ℤ) using 1
  ring

theorem signals (d j : ℕ) :
    Initial (d+2) (signal (phase j)) (9*(361*(addr d j:ℤ))) := by
  apply normalized
  rw [input,unpack (phase342 _),
    show scale*32+361*curve.read (curve.pivot d)+13*(361*(addr d j:ℤ))=
      scale*32+361*(curve.base d+13*(addr d j:ℤ)) by rw [Curve.base];ring,unscale]
  exact (address_rule d j).symm

end Window.Nineteen
