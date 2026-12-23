import Climb

/- A power of two still looks like one after reduction modulo
   2^t-1, and the visible power fixes the exponent modulo t. -/
namespace Window.Samples
open Window.K Window.Warning

def mask (t : ℕ) := 2^t - 1

theorem wrap (t e : ℕ) (lo : 2 ≤ t) :
    (2:ℕ)^e % mask t = 2^(e%t) := by
  have tp : 0 < t := by omega
  have large : (2:ℕ)^2 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0<2) lo
  have lt := Nat.mod_lt e tp
  have small : 2^(e%t) < mask t := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show e%t+1 ≤ t by omega)
    rw [Nat.pow_succ] at h
    unfold mask
    omega
  have reset : 2^t ≡ 1 [MOD mask t] := by
    exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (by omega : 1≤2^t)).mpr (dvd_refl _))
  have h := (reset.pow (e/t)).mul_left (2^(e%t))
  rw [←Nat.pow_mul,←Nat.pow_add,Nat.mod_add_div,one_pow,mul_one] at h
  exact Eq.trans h (Nat.mod_eq_of_lt small)

theorem exponent_mod (t e : ℕ) (lo : 2 ≤ t) :
    (2^e % mask t).log2 = e%t := by
  rw [wrap t e lo,Nat.log2_two_pow]

def freeOf (M k : ℕ) := ∀ j : Fin k, M.gcd (j.val+1) = 1
instance (M k : ℕ) : Decidable (freeOf M k) := by unfold freeOf;infer_instance

theorem count_mod (M k x y : ℕ) (ok : freeOf M k) (same : x ≡ y [MOD M]) :
    K.choose x k ≡ K.choose y k [MOD M] ∧ ways x k ≡ ways y k [MOD M] := by
  induction k with
  | zero => simp [K.choose,zero_limit,Nat.ModEq]
  | succ k ih =>
    obtain ⟨c,w⟩ := ih (fun i => ok ⟨i.val,by omega⟩)
    have next : K.choose x (k+1) ≡ K.choose y (k+1) [MOD M] := by
      apply Nat.ModEq.add_left_cancel c
      apply Nat.ModEq.cancel_left_of_coprime (ok ⟨k,by omega⟩)
      rw [adjacent,adjacent]
      exact (same.add_right _).mul c
    exact ⟨next,by rw [increment,increment]; exact w.add next⟩

def smallReading (k t x : ℕ) := (along (x%mask t) k).2 % mask t

def gate (k t x : ℕ) : Bool :=
  let y := smallReading k t x
  y == 2^y.log2

theorem smallReading_eq {k t n x : ℕ} (ok : freeOf (mask t) k) (same : n ≡ x [MOD mask t]) :
    smallReading k t x = ways n k % mask t := by
  rw [smallReading,along_exact]
  exact (count_mod _ _ _ _ ok ((Nat.mod_modEq x _).trans same.symm)).2

theorem gate_exact (k t x : ℕ) (lo : 2 ≤ t) (ok : freeOf (mask t) k) :
    gate k t x = true ↔ ∃ e : ℕ, ways x k ≡ 2^e [MOD mask t] := by
  simp only [gate,beq_iff_eq,smallReading_eq (n:=x) ok (Nat.ModEq.refl x)]
  constructor
  · intro eq
    refine ⟨(ways x k % mask t).log2,?_⟩
    rw [Nat.ModEq,←eq,Nat.mod_mod]
  · rintro ⟨e,h⟩
    rw [Nat.ModEq,wrap _ _ lo] at h
    rw [h,Nat.log2_two_pow]

theorem passage {k t n x : ℕ} (lo : 2 ≤ t) (ok : freeOf (mask t) k)
    (same : n ≡ x [MOD mask t]) (hit : Extra n k) : gate k t x = true := by
  obtain ⟨_,e,p⟩ := (power_iff _ _).mp hit
  exact (gate_exact _ _ _ lo ok).mpr ⟨e,by rw [←p]; exact (count_mod _ _ _ _ ok same.symm).2⟩

end Window.Samples
