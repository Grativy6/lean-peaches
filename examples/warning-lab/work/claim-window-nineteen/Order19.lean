import Address19
import Mathlib.NumberTheory.Multiplicity

namespace Window.Nineteen
open Window.PrimeBand Window.Growing

variable {x y d b : ℕ}

theorem turns (d x : ℕ) :
    2^(18*x) ≡ 1 [MOD 19^(d+1)] ↔ 19^d ∣ x := by
  have grow := Nat.emultiplicity_pow_sub_pow (by norm_num : Nat.Prime 19) (by decide)
    (x:=2^18) (y:=1) (by decide) (by decide) x
  rw [one_pow] at grow
  have basic : emultiplicity 19 ((2:ℕ)^18-1)=↑(1:ℕ) :=
    emultiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide)),pow_mul,
    pow_dvd_iff_le_emultiplicity,grow,basic,pow_dvd_iff_le_emultiplicity,
    Nat.cast_add,add_comm (d:ℕ∞)]
  exact ENat.add_le_add_iff_left (by simp)

theorem return19 (d x : ℕ) :
    2^x ≡ 1 [MOD 19^(d+1)] ↔ 18*19^d ∣ x := by
  constructor
  · intro h
    have c := h.of_dvd (dvd_pow_self 19 (Nat.succ_ne_zero d))
    have m := same_cycle (by decide : 2^18 ≡ 1 [MOD 19]) (Nat.mod_modEq x 18)
    have t : ∀ i : Fin 18, 2^i.val ≡ 1 [MOD 19] → i.val=0 := by decide +kernel
    have e : 18∣x := Nat.dvd_of_mod_eq_zero
      (t ⟨x%18,by omega⟩ (m.trans c))
    obtain ⟨y,rfl⟩ := e
    exact mul_dvd_mul (dvd_refl _) ((turns d y).mp h)
  · rintro ⟨i,rfl⟩
    rw [Nat.mul_assoc]
    exact (turns d _).mpr (dvd_mul_right _ _)

theorem cycle_exact (d x y : ℕ) :
    2^x ≡ 2^y [MOD 19^(d+1)] ↔ x ≡ y [MOD 18*19^d] := by
  refine ⟨?_,fun e => same_cycle ((return19 d _).mpr (dvd_refl _)) e⟩
  have odd : Odd (19^(d+1):ℕ) := Odd.pow (by decide : Odd (19:ℕ))
  intro h
  rcases le_total x y with le|le
  · exact (Nat.modEq_iff_dvd' le).mpr ((return19 d _).mp (subtract_power odd le h))
  · exact ((Nat.modEq_iff_dvd' le).mpr ((return19 d _).mp (subtract_power odd le h.symm))).symm

theorem cycle_left (d x y : ℕ) :
    left x ≡ left y [ZMOD (19:ℤ)^(d+1)] ↔ x ≡ y [MOD 18*19^d] := by
  have cast : left x ≡ left y [ZMOD (19:ℤ)^(d+1)] ↔
      2^16*(16:ℕ).factorial*2^x ≡ 2^16*(16:ℕ).factorial*2^y [MOD 19^(d+1)] := by
    rw [left,left,Window.Turn.norm,←Int.natCast_modEq_iff]
    push_cast
    rfl
  have cop : Nat.Coprime 19 (2^16*(16:ℕ).factorial) := by decide +kernel
  rw [cast,←cycle_exact]
  exact ⟨Nat.ModEq.cancel_left_of_coprime (cop.pow_left _).gcd_eq_one,fun e => e.mul_left _⟩

def phase (j : ℕ) := 5+342*j

theorem phase342 (j : ℕ) : phase j%342=5 := by unfold phase;omega
theorem phase18 (j : ℕ) : phase j%18=5 := by unfold phase;omega

theorem view_exact (d x y : ℕ) :
    view (phase x) ≡ view (phase y) [ZMOD (19:ℤ)^d] ↔ x ≡ y [MOD 19^d] := by
  rw [←unscale,←unpack (phase342 _),←unpack (phase342 _),cycle_left (d+1),phase,phase,
    pow_succ' _ d,←Nat.mul_assoc,Nat.ModEq.add_iff_left (Nat.ModEq.refl 5)]
  exact ⟨Nat.ModEq.mul_left_cancel' (by decide),fun e => e.mul_left' 342⟩

end Window.Nineteen
