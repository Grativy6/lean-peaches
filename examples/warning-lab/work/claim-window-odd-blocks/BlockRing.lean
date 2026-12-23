import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic

/- Binomial blocks, measured inside the 2-adic integers.
   All divisions below have a proof of divisibility at the point of use. -/
noncomputable section
namespace Window.Block
open Finset
abbrev R := ℤ_[2]
def One (x : R) : Prop := (2:R) ∣ x-1
def Smooth (f : ℕ → R) : Prop := ∀ a b : ℕ, 2*((a:R)-b) ∣ f a - f b

theorem two_ne : (2:R) ≠ 0 := by norm_num

theorem cast_dvd (k n : ℕ) : (2:R)^k ∣ (n:R) ↔ 2^k ∣ n := by
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (n:R) k).symm
  rw [Ideal.mem_span_singleton] at h
  have q := PadicInt.norm_int_le_pow_iff_dvd (p:=2) (k:=(n:ℤ)) (n:=k)
  rw [Int.cast_natCast,←Int.natCast_pow,Int.natCast_dvd_natCast] at q
  exact_mod_cast h.trans q

theorem unit_cast {z : ℕ} (h : Odd z) : IsUnit (z : R) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (Nat.coprime_two_left.mpr h))

theorem One.nodiv {x : R} (h : One x) : ¬(2:R) ∣ x := by
  intro d
  have bad : (2:R) ∣ 1 := by simpa using dvd_sub d h
  have := (cast_dvd 1 1).mp (by simpa using bad)
  contradiction

theorem One.ofOdd {n : ℕ} (h : Odd n) : One (n:R) := by
  obtain ⟨c,e⟩ := h
  refine ⟨c,?_⟩
  rw [e]
  push_cast
  ring

theorem One.mul {x y : R} (h : One x) (g : One y) : One (x*y) := by
  obtain ⟨c,e⟩ := h
  obtain ⟨d,f⟩ := g
  refine ⟨c*y+d,?_⟩
  linear_combination y*e+f

theorem One.add {x y : R} (h : One x) (g : (2:R) ∣ y) : One (x+y) := by
  unfold One
  rw [show x+y-1=x-1+y by ring]
  exact dvd_add h g

theorem One.inverse {x y : R} (h : One x) (e : x*y=1) : One y := by
  obtain ⟨c,f⟩ := h
  refine ⟨-c*y,?_⟩
  linear_combination e-y*f

theorem Smooth.constant (x : R) : Smooth (fun _ => x) :=
  fun _ _ => by simp

theorem Smooth.add {f g : ℕ → R} (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun a => f a + g a) := by
  intro a b
  rw [add_sub_add_comm]
  exact dvd_add (hf a b) (hg a b)

theorem Smooth.sub {f g : ℕ → R} (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun a => f a - g a) := by
  intro a b
  rw [sub_sub_sub_comm]
  exact dvd_sub (hf a b) (hg a b)

theorem Smooth.mul {f g : ℕ → R} (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun a => f a * g a) := by
  intro a b
  rw [show f a*g a-f b*g b = (f a-f b)*g a+f b*(g a-g b) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (hf a b) _) (dvd_mul_of_dvd_right (hg a b) _)

theorem Smooth.double {f : ℕ → R} (hf : Smooth f) (c : ℕ) (a b : ℕ) :
    2*(2*((a:R)-b)) ∣ f (2*a+c) - f (2*b+c) := by
  have h := hf (2*a+c) (2*b+c)
  push_cast at h
  rwa [show 2*(2*(a:R)+c-(2*b+c))=2*(2*(a-b)) by ring] at h

theorem Smooth.down {f : ℕ → R} (hf : Smooth f) (c : ℕ) :
    Smooth (fun a => f (2*a+c)) :=
  fun a b => dvd_trans (dvd_mul_left _ _) (hf.double c a b)

theorem Smooth.average {f : ℕ → R} (hf : Smooth f) :
    ∃ g, Smooth g ∧ ∀ a, f (2*a) + f (2*a+1) = 2*g a := by
  have avg (a : ℕ) : (2:R) ∣ f (2*a) + f (2*a+1) := by
    have d : (2:R) ∣ f (2*a+1) - f (2*a) := dvd_trans (dvd_mul_right _ _) (hf _ _)
    rw [show f (2*a)+f (2*a+1) = 2*f (2*a)+(f (2*a+1)-f (2*a)) by ring]
    exact dvd_add (dvd_mul_right _ _) d
  choose g hg using avg
  refine ⟨g,?_,hg⟩
  intro a b
  apply (mul_dvd_mul_iff_left two_ne).mp
  rw [mul_sub _ (g a),←hg,←hg,add_sub_add_comm]
  exact dvd_add (hf.double 0 a b) (hf.double 1 a b)

end Window.Block
