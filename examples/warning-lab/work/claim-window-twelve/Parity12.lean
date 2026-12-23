import Depend12
import FiveSwaps
noncomputable section
namespace Twelve
open Polynomial Finset

abbrev Table := L → J → ℕ
abbrev Back := J → L → (ℕ × ℕ)
abbrev R := ZMod (2^20)
abbrev U := ZMod (2^23)
def dot (v : V) (x : V) := ∑ j, v j * x j
def dotR (v : V) (x : V) : R := ↑(dot v x)

-- Block triangular recovery. Only the first seventeen columns must
-- be diagonal. The pivot on the eighteenth is tested separately.
def entry (v e : Table) (b : Back) (i j : J) : ℕ :=
  ∑ t : L, ((b i t).1 * v t j + (b i t).2 * e t j)

def Inverse (v e : Table) (b : Back) : Prop :=
  (∀ i j : J, j ≠ 17 → entry v e b i j % 1048576 = if i=j then 1 else 0) ∧
  entry v e b 17 17 % 1048576 ≠ 0

def gain (i : J) : ℕ := if i=17 then 0 else 1

theorem recover (v e : Table) (b : Back) (inv : Inverse v e b)
    (x : V) (i : J) :
    ∑ t : L, ((b i t).1 * dotR (v t) x + (b i t).2 * dotR (e t) x) =
      (gain i:R) * (x i : R) + (entry v e b i 17:R) * (x 17:R) := by
  have diag (j : J) :
      (∑ t : L, (((b i t).1:R) * (v t j:R) + (b i t).2 * (e t j:R))) =
      (if i=j then (gain i:R) else 0) + (if j=17 then (entry v e b i 17:R) else 0) := by
    rw [show (∑ t : L, (((b i t).1:R) * (v t j:R) + (b i t).2 * (e t j:R))) =
          (entry v e b i j:R) by simp [entry]]
    by_cases h : j=17
    · subst j
      by_cases hi : i=17 <;> simp [hi,gain]
    · have d : (entry v e b i j:R) = (((if i=j then 1 else 0):ℕ):R) := by
        rw [ZMod.natCast_eq_natCast_iff]
        change entry v e b i j % 1048576 = _ % 1048576
        rw [inv.1 i j h]
        split <;> decide
      rw [d]
      by_cases hi : i=j
      · subst i; simp [gain,h]
      · simp [hi,h]
  calc
    _ = ∑ j, (∑ t : L, (((b i t).1:R) * (v t j:R) + (b i t).2 * (e t j:R))) * (x j:R) := by
      simp only [dotR,dot,Nat.cast_sum,Nat.cast_mul,mul_sum,← sum_add_distrib,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro t _
      ring
    _ = _ := by simp [diag,add_mul,ite_mul,sum_add_distrib]

private theorem pivot (a x y : ℕ) (ha : a % 1048576 ≠ 0)
    (e : (a:R)*x = (a:R)*y) : x % 2 = y % 2 := by
  suffices h : ∀ s t : ℕ, s ≤ t → (a:R)*t = (a:R)*s → t%2 = s%2 by
    rcases le_total y x with l|l
    · exact h y x l e
    · exact (h x y l e.symm).symm
  intro s t st eq
  have dvd : 2^20 ∣ a*(t-s) := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_mul,Nat.cast_sub st,mul_sub]
    exact sub_eq_zero.mpr eq
  obtain ⟨z,hz⟩ := dvd
  have cap : ¬2^(19+1) ∣ a := by change ¬1048576 ∣ a; omega
  have div : a ∣ z*2^20 := ⟨t-s,by rw [hz,mul_comm z]⟩
  obtain ⟨q,hq⟩ := Window.Warning.trim_twos div cap
  have sub : t-s = q*2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a by omega)
    rw [hz,←mul_assoc,←hq]
    ring
  omega

theorem parity (v e : Table) (b : Back) (inv : Inverse v e b)
    (x y : V) (hv : ∀ t, dot (v t) x = dot (v t) y)
    (he : ∀ t, dotR (e t) x = dotR (e t) y) (i : J) :
    x i % 2 = y i % 2 := by
  have h (j : J) :
      (gain j:R) * x j + (entry v e b j 17:R) * x 17 =
      (gain j:R) * y j + (entry v e b j 17:R) * y 17 := by
    rw [← recover _ _ _ inv x,← recover _ _ _ inv y]
    apply sum_congr rfl
    intro t _
    rw [he t,show dotR (v t) x = dotR (v t) y by unfold dotR;rw [hv]]
  have bottom := h 17
  simp [gain] at bottom
  have lo := pivot _ _ _ inv.2 bottom
  by_cases j : i = 17
  · subst i;omega
  let w := entry v e b i 17
  have eq : ((1*x i + w*x 17:ℕ):R) = ((1*y i + w*y 17:ℕ):R) := by
    simpa [gain,j,w] using h i
  rw [ZMod.natCast_eq_natCast_iff] at eq
  change (1*x i+w*x 17)%1048576 = (1*y i+w*y 17)%1048576 at eq
  have z : w*x 17%2=w*y 17%2 := by rw [Nat.mul_mod,lo,←Nat.mul_mod]
  omega

theorem pow25 (n m : ℕ) (e : (25:U)^n = 25^m) : (n:R) = (m:R) := by
  let u : Uˣ := ⟨25,1006633,by decide,by decide⟩
  have e' : u^n = u^m := by apply Units.ext;simpa [u] using e
  have ord : orderOf u = 2^20 :=
    orderOf_eq_prime_pow (n:=19) (p:=2)
      (by intro h; have q := congrArg Units.val h
          exact (by decide : (25:U)^524288 ≠ 1) (by simpa [u] using q))
      (by apply Units.ext; norm_num [u]; decide)
  rw [ZMod.natCast_eq_natCast_iff,← ord]
  exact pow_eq_pow_iff_modEq.mp e'

def unitProduct (u : J → Dˣ) (x : V) : D := ∏ j, ((u j:D)^2)^x j

theorem unit_sig (e : V) (u : J → Dˣ) (h : ∀ j, rz 23 ((u j:D)^2) = 25^(e j))
    (x : V) : rz 23 (unitProduct u x) = 25 ^ dot e x := by
  unfold unitProduct dot
  rw [map_prod,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro j _
  rw [map_pow,h,pow_mul]

theorem unit_mod (u : J → Dˣ) (x : V) : rz 2 (unitProduct u x) = 1 := by
  have rule : ∀ a b : ZMod 4, a*b = 1 → a^2 = 1 := by decide
  have sq (j : J) : rz 2 ((u j:D)^2) = 1 := by
    rw [map_pow]
    apply rule _ (rz 2 ((u j)⁻¹:Dˣ))
    rw [← map_mul]
    simp
  simp only [unitProduct,map_prod,map_pow]
  apply prod_eq_one
  intro j _
  rw [←map_pow,sq,one_pow]

theorem unit_nonzero (u : J → Dˣ) (x : V) : unitProduct u x ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (pow_ne_zero _ (u j).ne_zero)

theorem unit_sq (u : J → Dˣ) (x y : V)
    (h : unitProduct u x ^ 2 = unitProduct u y ^ 2) :
    unitProduct u x = unitProduct u y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with good | bad
  · exact good
  · have d := congrArg (rz 2) bad
    rw [map_neg,unit_mod,unit_mod] at d
    exact False.elim ((by decide : (1:ZMod 4) ≠ -1) d)

end Twelve
