import LocalSign
import Table16
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}

open Window.Warning.Lift

def spot (x i : ℕ) := if i=0 then x+1 else x-2*(i-1)

def record (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2*record f j+f j

def bright (s : Fin 16) := record (fun i => bit (unit (spot (seed33 s) i))) 10
def shadow (r : ℕ) := record (fun i => bit ((spot (r+6435) i).gcd 6435)) 10

theorem record_eq {f g : ℕ → ℕ} (h : ∀ i<j, f i=g i) : record f j=record g j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [record,record,ih (fun _ c => h _ (by omega)),h j (by omega)]

theorem shift_same {x z v : ℕ} (i : ℕ) (hi : i<10) (xlo : 16≤x) (zlo : 16≤z)
    (same : x ≡ z [MOD v]) : spot x i ≡ spot z i [MOD v] := by
  unfold spot
  split
  · exact same.add_right _
  exact Nat.ModEq.sub (by omega) (by omega) same (Nat.ModEq.refl _)

theorem seed_data : ∀ s : Fin 16, 16≤seed33 s ∧
    ∀ i : Fin 10, Ready (spot (seed33 s) i.val) := by
  unfold Ready
  decide +kernel

theorem base_digits (hit : Extra n 16) (late : n≠33) :
    n ≡ seed33 (branch 4 n) [MOD 2^37] := by
  have v := (certificate_iff _ _ _ _ valid33 n).mp (later_hit 4 n hit late)
  have lt : seed33 (branch 4 n)<2^37 := (valid33 _).2.1
  exact v.trans (Nat.mod_eq_of_lt lt).symm

theorem test_bit (odd : b%2=1) (e : ways n 16=2^b) (lo : 16<n) (hi : 16≤b)
    (i : ℕ) (short : i<10) :
    ∃ w u : ℕ, w%2=1 ∧ spot n i∣6435*((7*(2^w-1))*2^u) := by
  unfold spot
  split
  · exact ⟨b,4,odd,neighbor16 e⟩
  exact ⟨_,_,by omega,shifted16 (j:=2*(i-1)) (by omega) lo (by omega) e⟩

/-- One record from the low four bits and another from an odd modulus. -/
theorem ten (lo : 16<n) (odd : b%2=1) (e : ways n 16=2^b) :
    bright (branch 4 n) = shadow (n%6435) := by
  have hit : Extra n 16 := (power_iff ..).mpr ⟨lo,b,e⟩
  have late : n≠33 := by
    intro w
    rw [w,show ways 33 16=2^32 from (odd_half 16).1] at e
    have t := (Nat.pow_right_injective (by decide : 1<2)) e
    omega
  have large : 16≤b := by
    have d := halfway_divides _ _ hit
    rw [e] at d
    have t := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp d
    omega
  apply record_eq
  intro i small
  obtain ⟨left,ok⟩ := seed_data (branch 4 n)
  obtain ⟨w,u,o,v⟩ := test_bit odd e lo large i small
  have a := predictable (shift_same i small lo.le left (base_digits hit late))
    (ok ⟨i,small⟩) o v
  have congr : n ≡ n%6435+6435 [MOD 6435] :=
    (Nat.mod_modEq ..).symm.trans (Nat.ModEq.symm (Nat.add_mod_right ..))
  exact a.trans (congrArg bit (shift_same i small lo.le (by omega) congr).gcd_eq)

end Window.Signs
