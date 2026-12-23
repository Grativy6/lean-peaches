import Order19

namespace Window.Nineteen
open Window.Fold

def square (d : ℕ) (w : ℤ) := ∃ z : ℤ, z^2 ≡ w [ZMOD (19:ℤ)^d]

def bright : Finset ℕ := {1,4,9,16,6,17,11,7,5}
def digit (x : ℤ) := (x%19).toNat

variable {x w : ℤ} {d : ℕ}

theorem digit_ok (x : ℤ) : (digit x:ℤ) ≡ x [ZMOD 19] := by
  unfold digit
  rw [Int.toNat_of_nonneg (by omega)]
  exact Int.emod_emod _ _

theorem digit_lt (x : ℤ) : digit x < 19 := by unfold digit;omega

theorem basic_digit :
    (∀ j : Fin 19, j.val≠0 → digit ((j.val:ℤ)^2) ∈ bright) ∧
    (∀ i : Fin 19, i.val∈bright → ∃ j u : Fin 19,
      (j.val:ℤ)^2 ≡ i.val [ZMOD 19] ∧
      (u.val:ℤ)*(2*j.val) ≡ 1 [ZMOD 19]) := by decide +kernel

theorem first_square (h : square (d+1) w) (unit : ¬(19:ℤ)∣w) :
    digit w∈bright := by
  obtain ⟨z,a⟩ := h
  have e := a.of_dvd (dvd_pow_self 19 (Nat.succ_ne_zero d))
  have pos : digit z≠0 := by
    intro zero
    have hd := (digit_ok z).dvd_iff.mp (by rw [zero];simp)
    exact unit (e.dvd_iff.mp (dvd_pow hd (by decide)))
  have r := basic_digit.1 ⟨digit z,digit_lt z⟩ pos
  have f := ((digit_ok z).pow 2).trans e
  have eq : digit ((digit z:ℤ)^2)=digit w := congrArg Int.toNat f
  rwa [←eq]

theorem bright_square (h : digit w∈bright) (d : ℕ) : square (d+1) w := by
  obtain ⟨j,u,hj,hu⟩ := basic_digit.2 ⟨_,digit_lt w⟩ h
  let z := (j.val:ℤ)
  let f := fun x : ℤ => 2*z*x + 19*x^2
  have shape : Near 19 (2*z) u.val f :=
    ⟨hu,0,(fun x => x^2),fun e => e.pow 2,by intro x;rw [zero_add]⟩
  obtain ⟨y,eq⟩ := Int.modEq_iff_dvd.mp (hj.trans (digit_ok w))
  let t := solve u.val f y d
  have a : f t ≡ y [ZMOD (19:ℤ)^d] := shape.solves _ _
  refine ⟨z+19*t,?_⟩
  rw [show w=z^2+19*y by change w-z^2=19*y at eq;omega,pow_succ']
  have e : (z+19*t)^2=z^2+19*f t := by unfold f;ring
  rw [e]
  exact a.mul_left'.add_left _

theorem unit_square (unit : ¬(19:ℤ)∣w) :
    square (d+1) w ↔ digit w∈bright :=
  ⟨fun h => first_square h unit,fun h => bright_square h _⟩

theorem square_drop (d : ℕ) (w : ℤ) (div : (19:ℤ)∣w) :
    square (d+2) w ↔ (361:ℤ)∣w ∧ square d (w/361) := by
  have eq : (19:ℤ)^(d+2)=361*19^d := by rw [pow_add,mul_comm];norm_num
  constructor
  · rintro ⟨z,h⟩
    have dz : (19:ℤ)∣z^2 :=
      (h.of_dvd (dvd_pow_self 19 (by omega))).dvd_iff.mpr div
    have prim : Prime (19:ℤ) := by norm_num
    obtain ⟨t,rfl⟩ := prim.dvd_of_dvd_pow dz
    rw [eq,show (19*t)^2=361*t^2 by ring] at h
    have block : (361:ℤ)∣w :=
      (h.of_dvd (dvd_mul_right _ _)).dvd_iff.mp (dvd_mul_right _ _)
    refine ⟨block,t,Int.ModEq.mul_left_cancel' (by decide : (361:ℤ)≠0) ?_⟩
    rw [Int.mul_ediv_cancel' block]
    exact h
  · rintro ⟨block,t,h⟩
    refine ⟨19*t,?_⟩
    rw [eq,show (19*t)^2=361*t^2 by ring]
    have e : 361*t^2 ≡ 361*(w/361) [ZMOD (361:ℤ)*19^d] := h.mul_left'
    rwa [Int.mul_ediv_cancel' block] at e

theorem all_zero (w : ℤ) : square 0 w := ⟨0,by simp [Int.ModEq]⟩

theorem single (w : ℤ) : square 1 w ↔ (19:ℤ)∣w ∨ digit w∈bright := by
  by_cases dvd : (19:ℤ)∣w
  · exact iff_of_true ⟨0,by simpa using (Int.modEq_zero_iff_dvd.mpr dvd).symm⟩ (Or.inl dvd)
  · rw [or_iff_right dvd]
    exact unit_square dvd

end Window.Nineteen
