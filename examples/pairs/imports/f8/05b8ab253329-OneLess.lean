import FourteenSwaps
import TwoCounters

/- These readings come from the actual last line of the fourteen-swap
   argument. Keep the coefficient of the last unknown in every row. -/
noncomputable section
namespace OneLess
open Fourteen Narrow Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def last (i : H) (a : Fin 9) (b : Fin 5) (c : Fin 7) (d : Fin 11) (e : Fin 13) : J → ℕ :=
  fun j => score i j (lastLine i a b c d e)

def hard : J → ℕ := last 3 2 4 1 7 3

theorem low_zero : ∀ j, hard j % 2=0 := by
  unfold hard last score
  simp only [sum_eleven]
  decide +kernel

theorem bottom : hard 19 % 8388608 = 4194304 := by
  unfold hard last score
  simp only [sum_eleven]
  decide +kernel

theorem shell (i : H) (a : Fin 9) (b : Fin 5) (c : Fin 7) (d : Fin 11) (e : Fin 13) :
    last i a b c d e 19 % 8388608 = pivotValue i a b c d e % 8388608 := by
  unfold pivotValue leftSide rightSide
  rw [←base_code,←patch_code,←patch_code,←patch_code,←patch_code,←patch_code]
  unfold last lastLine
  rw [add_score,add_score,add_score,add_score,add_score]
  omega

theorem actual (i : H) (a : Fin 9) (b : Fin 5) (c : Fin 7) (d : Fin 11) (e : Fin 13) (j : J) :
    Fits 23 2 (last i a b c d e 19) (last i a b c d e j) := by
  constructor
  · exact fun h => last_entry i a b c d e (Nat.mod_eq_zero_of_dvd h)
  right
  by_cases exceptional : pivotValue i a b c d e % 4194304=0
  · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := (lost_at_twenty_two i a b c d e).mp exceptional
    exact Or.inl (Nat.dvd_of_mod_eq_zero (low_zero j))
  · right
    intro bad
    have gone : last i a b c d e 19 % 4194304 = 0 := Nat.mod_eq_zero_of_dvd bad
    have e := shell i a b c d e
    omega

def Retains (q : ℕ) :=
  ∀ i a b c d e j, Reads q 2 (last i a b c d e 19) (last i a b c d e j)

theorem sharp (q : ℕ) : Retains q ↔ 23≤q := by
  constructor
  · intro ok
    by_contra! small
    have low : 2^q ∣ hard 19 := by
      apply dvd_trans (Nat.pow_dvd_pow 2 (by omega : q≤22))
      have h := bottom
      exact Nat.dvd_of_mod_eq_zero (show hard 19 % 4194304=0 by omega)
    have w := low_zero 0
    have h := ok 3 2 4 1 7 3 0 (hard 0/2) 0 0 1 (by
      change Same q 2 (hard 19) (hard 0) _ _ _ _
      constructor
      · simp [Nat.ModEq,Nat.mod_eq_zero_of_dvd low]
      · simp only [Nat.ModEq,mul_zero,mul_one,add_zero,zero_add]
        rw [show 2*(hard 0/2)=hard 0 by omega])
    omega
  · intro high i a b c d e j x y l m h
    have dv := Nat.pow_dvd_pow 2 high
    exact forward (by decide : 2≤23) (Or.inr rfl) (actual i a b c d e j)
      x y l m ⟨h.1.of_dvd dv,h.2.of_dvd dv⟩

def reading (j : J) (x : V) := gain j * x j + hard j * x 19

/-- A single pair fools all twenty reduced rows at once. -/
theorem tie :
    ∃ x y : V, x 19 % 2 ≠ y 19 % 2 ∧ ∀ j, reading j x ≡ reading j y [MOD 2^22] := by
  let x : V := fun j => if j=19 then 0 else hard j/2
  let y : V := fun j => if j=19 then 1 else 0
  refine ⟨x,y,by simp [x,y],?_⟩
  intro j
  have h := low_zero j
  by_cases eq : j=19
  · subst j
    have w := bottom
    change reading 19 x % 4194304 = reading 19 y % 4194304
    simp [reading,gain,x,y]
    omega
  · simp only [reading,gain,x,y,ite_eq_left,eq,ite_false,mul_zero,mul_one,add_zero,zero_add,Nat.ModEq]
    rw [show 2*(hard j/2)=hard j by omega]

abbrev E := ZMod (2^23)
abbrev Reduced := ZMod (2^26)
def cut : R →+* E := ZMod.castHom (by decide) _
def shave : U →+* Reduced := ZMod.castHom (by decide) _

theorem digit (n m : ℕ) (h : (25:Reduced)^n=25^m) : (n:E)=(m:E) := by
  let u : Reducedˣ := ⟨25,42949673,by decide,by decide⟩
  have eq : u^n=u^m := by apply Units.ext;simpa [u] using h
  have ord : orderOf u=2^23 :=
    orderOf_eq_prime_pow (n:=22) (p:=2)
      (by intro h;have q := congrArg Units.val h
          exact (by decide : (25:Reduced)^4194304 ≠ 1) (by simpa [u] using q))
      (by apply Units.ext;norm_num [u];decide)
  rw [ZMod.natCast_eq_natCast_iff,←ord]
  exact pow_eq_pow_iff_modEq.mp eq

theorem small_signature (u : J → Dˣ) (es : V)
    (he : ∀ j, rz 26 ((u j:D)^2) = 25^(es j)) (x : V) :
    rz 26 (unitProduct u x) = 25 ^ dot es x := by
  unfold unitProduct dot
  rw [map_prod,←prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  rw [map_pow,he,pow_mul]

theorem reduce_reading (z : D) (e : ℕ) (test : rz 27 z = 25^e) : rz 26 z=25^e := by
  have h := congrArg shave test
  rw [map_pow,map_ofNat] at h
  rw [←h]
  exact (PadicInt.cast_toZModPow 26 27 (by decide) z).symm

end OneLess
