import Tangent
namespace Window.PrimeBand
open Window.Turn

def Responsive (s : Tape) (p x : ℕ) :=
  ∃ v : ℤ, v*slope x s ≡ 1 [ZMOD (p:ℤ)]

def Still (s : Tape) (p x : ℕ) := slope x s ≡ 0 [ZMOD (p:ℤ)]

variable {p q x y d : ℕ} {s : Tape} {v : ℤ}

theorem Responsive.move (h : Responsive s p x) (eq : x ≡ y [MOD p]) :
    Responsive s p y := by
  obtain ⟨i,e⟩ := h
  exact ⟨i,((slope_agrees s eq).symm.mul_left i).trans e⟩

theorem Still.move (h : Still s p x) (eq : x ≡ y [MOD p]) :
    Still s p y := (slope_agrees s eq).symm.trans h

theorem Still.constant (h : Still s p x) (early : p∣q) (eq : x ≡ y [MOD q]) :
    atRow s x ≡ atRow s y [ZMOD (q:ℤ)*p] := by
  symm
  apply (shift_value early eq s).trans
  have t : (p:ℤ) ∣ slope x s := h.symm.dvd_iff.mp (dvd_zero _)
  rw [Int.modEq_iff_dvd,sub_add_eq_sub_sub,sub_self,zero_sub,dvd_neg]
  exact mul_dvd_mul (Nat.modEq_iff_dvd.mp eq) t

theorem Responsive.refine (h : Responsive s p x)
    (early : p∣q) (eq : x ≡ y [MOD q])
    (more : atRow s x ≡ atRow s y [ZMOD (q:ℤ)*p]) : x ≡ y [MOD q*p] := by
  have u := more.trans (shift_value early eq s)
  rw [Int.modEq_iff_dvd,add_sub_cancel_left] at u
  obtain ⟨a,e⟩ := h
  have dv := mul_dvd_mul (Nat.modEq_iff_dvd.mp eq) (Int.modEq_iff_dvd.mp e)
  have out : (q:ℤ)*p ∣ ((y:ℤ)-x) := by
    have g := dvd_add dv (dvd_mul_of_dvd_left u a)
    convert g using 1
    ring
  rw [Nat.modEq_iff_dvd,Nat.cast_mul]
  exact out

theorem Responsive.separates (h : Responsive s p x)
    (same : x ≡ y [MOD p]) (full : atRow s x ≡ atRow s y [ZMOD ((p^d:ℕ):ℤ)]) :
    x ≡ y [MOD p^d] := by
  induction d with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ d ih =>
    by_cases bottom : d=0
    · simpa [bottom] using same
    have early := Nat.pow_dvd_pow p (Nat.le_succ d)
    have prev := ih (full.of_dvd (by exact_mod_cast early))
    rw [pow_succ] at full ⊢
    rw [Nat.cast_mul] at full
    exact h.refine (dvd_pow_self _ bottom) prev full

theorem Responsive.choose (h : Responsive s p x) (pos : 0<p) (early : p∣q)
    (near : atRow s x ≡ v [ZMOD (q:ℤ)]) :
    ∃ i < p, atRow s (x+q*i) ≡ v [ZMOD (q:ℤ)*p] := by
  obtain ⟨u,eu⟩ := Int.modEq_iff_dvd.mp near
  obtain ⟨a,e⟩ := h
  let t := u*a%(p:ℤ)
  have small : 0≤t := Int.emod_nonneg _ (by omega)
  have big : t<(p:ℤ) := Int.emod_lt_of_pos _ (by omega)
  have matchT : (t.toNat:ℤ) ≡ u*a [ZMOD (p:ℤ)] := by
    rw [Int.toNat_of_nonneg small]
    exact Int.emod_emod _ _
  have disk : (t.toNat:ℤ)*slope x s ≡ u [ZMOD (p:ℤ)] := by
    apply (matchT.mul_right _).trans
    rw [mul_assoc]
    simpa using e.mul_left u
  refine ⟨t.toNat,by omega,(take_step early x _ s).trans ?_⟩
  rw [Int.modEq_iff_dvd,sub_add_eq_sub_sub,eu,←mul_sub]
  exact mul_dvd_mul (dvd_refl _) (Int.modEq_iff_dvd.mp disk)

end Window.PrimeBand
