import FullReturn

namespace Window.PrimeBand
open Window.Turn

def atRow (s : Tape) (n : ℕ) := value (shift 16 n) s

def slope (n : ℕ) : Tape → ℤ
  | [] => 0
  | _::xs => 2*atRow xs n + shift 16 n*slope n xs

variable {p x y : ℕ} {s : Tape}

theorem input_agrees (h : x ≡ y [MOD p]) :
    shift 16 x ≡ shift 16 y [ZMOD (p:ℤ)] :=
  (((Int.natCast_modEq_iff.mpr h).mul_left 2).sub_right 16).add_right 3

theorem row_agrees (s : Tape) (h : x ≡ y [MOD p]) :
    atRow s x ≡ atRow s y [ZMOD (p:ℤ)] := by
  induction s with
  | nil => exact Int.ModEq.refl 0
  | cons a s ih => exact ((input_agrees h).mul ih).add_left a

theorem slope_agrees (s : Tape) (h : x ≡ y [MOD p]) :
    slope x s ≡ slope y s [ZMOD (p:ℤ)] := by
  induction s with
  | nil => exact Int.ModEq.refl 0
  | cons a s ih => exact ((row_agrees s h).mul_left 2).add ((input_agrees h).mul ih)

theorem at_cons (a : ℤ) (s : Tape) (x : ℕ) :
    atRow (a::s) x=a+shift 16 x*atRow s x := rfl

-- The exact integer remainder gives both propagation and uniqueness.
theorem tangent (s : Tape) (x y : ℕ) :
    ∃ c : ℤ, atRow s y = atRow s x + (y-x:ℤ)*slope x s + (y-x:ℤ)^2*c := by
  induction s with
  | nil => exact ⟨0,by simp [atRow,value,slope]⟩
  | cons a s ih =>
    obtain ⟨c,e⟩ := ih
    refine ⟨shift 16 y*c+2*slope x s,?_⟩
    rw [at_cons,at_cons,e,slope]
    unfold shift
    ring

theorem shift_value {q : ℕ} (small : p ∣ q) (h : x ≡ y [MOD q]) (s : Tape) :
    atRow s y ≡ atRow s x + (y-x:ℤ)*slope x s [ZMOD (q:ℤ)*p] := by
  obtain ⟨c,eq⟩ := tangent s x y
  symm
  rw [eq,Int.modEq_iff_dvd,add_sub_cancel_left,sq]
  have a := Nat.modEq_iff_dvd.mp h
  exact dvd_mul_of_dvd_left (mul_dvd_mul a (dvd_trans (by exact_mod_cast small :
    (p:ℤ)∣q) a)) _

theorem take_step {q : ℕ} (small : p∣q) (x i : ℕ) (s : Tape) :
    atRow s (x+q*i) ≡ atRow s x + (q:ℤ)*((i:ℤ)*slope x s) [ZMOD (q:ℤ)*p] := by
  have h : x+q*i ≡ x [MOD q] := Nat.add_mul_mod_self_left _ _ _
  have e := shift_value small h.symm s
  push_cast at e
  rwa [add_sub_cancel_left,mul_assoc] at e

end Window.PrimeBand
