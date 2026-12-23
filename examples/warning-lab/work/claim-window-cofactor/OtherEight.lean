import Adjacent
import Survivors
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

open Window.Signs Window.Warning.Lift

def other (s : Fin 16) := record (fun i => bit (Window.Signs.unit (seed33 s-(2*i+1)))) 8
def pattern (r : ℕ) := record (fun i => bit ((r+6435-(2*i+1)).gcd 6435)) 8

theorem prepared : ∀ s : Fin 16, ∀ i : Fin 8, Ready (seed33 s-(2*i.val+1)) := by
  unfold Ready
  decide +kernel

theorem eight (lo : 16<n) (late : n≠33) (even : b%2=0) (eq : ways n 16=2^b) :
    other (branch 4 n)=pattern (n%6435) := by
  have hit : Extra n 16 := (power_iff ..).mpr ⟨lo,b,eq⟩
  have wide : 16≤b := by
    have v := halfway_divides _ _ hit
    rw [eq] at v
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp v
    omega
  apply record_eq
  intro i hi
  let s := branch 4 n
  have high : 2*i+1 ≤ seed33 s := le_trans (by omega) (seed_data s).1
  have left : n-(2*i+1) ≡ seed33 s-(2*i+1) [MOD 2^37] :=
    Nat.ModEq.sub (by omega) high (base_digits hit late) (Nat.ModEq.refl _)
  have prior : n ≡ n%6435+6435 [MOD 6435] :=
    (Nat.mod_modEq ..).symm.trans (Nat.ModEq.symm (Nat.add_mod_right ..))
  have right : n-(2*i+1) ≡ n%6435+6435-(2*i+1) [MOD 6435] :=
    Nat.ModEq.sub (by omega) (by omega) prior (Nat.ModEq.refl _)
  have z := predictable left (prepared s ⟨i,hi⟩)
    (show (b-(2*i+1))%2=1 by omega) (shifted16 (by omega) lo (by omega) eq)
  exact z.trans (congrArg bit right.gcd_eq)

def fromEight : ℕ → List ℕ
  | 102 => [0,8]
  | 30 => [1]
  | 51 => [2,10]
  | 11 => [3]
  | 153 => [4,12]
  | 37 => [5]
  | 204 => [6,14]
  | 146 => [7]
  | 65 => [9]
  | 164 => [11]
  | 208 => [13]
  | 104 => [15]
  | _ => []

theorem decodeEight : ∀ s : Fin 16, s.val∈fromEight (other s) := by decide +kernel

theorem eight_cost : ∀ s t : Fin 16,
    other s=other t ↔ (s=t ∨ s.val%2=0 ∧ s.val%8=t.val%8) := by decide +kernel

def stages (kind r : ℕ) :=
  if kind=0 then fromEight (pattern r) else readBack (shadow r)

theorem permits (lo : 16<n) (late : n≠33) (eq : ways n 16=2^b) :
    n%16∈stages (b%2) (n%6435) := by
  by_cases h : b%2=0
  · rw [stages,ite_eq_left h,←eight lo late h eq]
    exact decodeEight (branch 4 n)
  rw [stages,ite_eq_right h,←ten lo (by omega) eq]
  exact listed (branch 4 n)

theorem same_eight (lx : 16<x) (ly : 16<y) (dx : x≠33) (dy : y≠33)
    (ex : a%2=0) (ey : b%2=0) (sx : ways x 16=2^a) (sy : ways y 16=2^b)
    (g : x%6435=y%6435) :
    x%8=y%8 ∧ (x%2=1 → x%16=y%16) := by
  have pair := eight lx dx ex sx
  rw [g,←eight ly dy ey sy] at pair
  rcases (eight_cost _ _).mp pair with h|⟨h,t⟩
  · have u : x%16=y%16 := congrArg Fin.val h
    omega
  change x%16%2=0 at h
  change x%16%8=y%16%8 at t
  omega

end Window.Cofactor
