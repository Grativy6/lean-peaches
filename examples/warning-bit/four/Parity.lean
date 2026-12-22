import Depend
noncomputable section
namespace Four
open Polynomial Finset

abbrev Table := L → J → ℕ
abbrev Back := J → L → (ℕ × ℕ)
abbrev R := ZMod (2^11)
abbrev U := ZMod (2^14)
def dot (v : V) (x : V) := ∑ j, v j * x j
def dotR (v : V) (x : V) : R := ↑(dot v x)

-- Left inverse up to the factor 1024 modulo 2048.
def Inverse (v e : Table) (b : Back) : Prop :=
  ∀ i j : J, (∑ t : L, ((b i t).1 * v t j + (b i t).2 * e t j)) % 2048 =
    if i=j then 1024 else 0

theorem recover (v e : Table) (b : Back) (inv : Inverse v e b)
    (x : V) (i : J) :
    ∑ t : L, ((b i t).1 * dotR (v t) x + (b i t).2 * dotR (e t) x) =
      (1024:R) * (x i : R) := by
  have diag (j : J) :
      (∑ t : L, (((b i t).1:R) * (v t j:R) + (b i t).2 * (e t j:R))) =
      if i=j then 1024 else 0 := by
    let n := ∑ t : L, ((b i t).1 * v t j + (b i t).2 * e t j)
    have q : (n:R) = ((if i=j then 1024 else 0 : ℕ):R) := by
      rw [ZMod.natCast_eq_natCast_iff]
      change n % 2048 = _ % 2048
      have a : n % 2048 = _ := inv i j
      rw [a]; split <;> decide
    simpa [n] using q
  calc
    _ = ∑ j, (∑ t : L, (((b i t).1:R) * (v t j:R) + (b i t).2 * (e t j:R))) * (x j:R) := by
      simp only [dotR,dot,Nat.cast_sum,Nat.cast_mul,mul_sum,← sum_add_distrib,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro t _
      ring
    _ = _ := by simp [diag,ite_mul]

theorem parity (v e : Table) (b : Back) (inv : Inverse v e b)
    (x y : V) (hv : ∀ t, dot (v t) x = dot (v t) y)
    (he : ∀ t, dotR (e t) x = dotR (e t) y) (i : J) :
    x i % 2 = y i % 2 := by
  have h : (1024:R) * (x i:R) = (1024:R) * (y i:R) := by
    rw [← recover _ _ _ inv x,← recover _ _ _ inv y]
    apply sum_congr rfl
    intro t _
    rw [he t,show dotR (v t) x = dotR (v t) y by unfold dotR;rw [hv]]
  have eq : ((1024 * x i:ℕ):R) = ((1024 * y i:ℕ):R) := by push_cast;exact h
  rw [ZMod.natCast_eq_natCast_iff] at eq
  change 1024*x i % 2048 = 1024*y i % 2048 at eq
  omega

theorem pow25 (n m : ℕ) (e : (25:U)^n = 25^m) : (n:R) = (m:R) := by
  let u : Uˣ := ⟨25,7209,by decide,by decide⟩
  have e' : u^n = u^m := by apply Units.ext;simpa [u] using e
  have ord : orderOf u = 2^11 :=
    orderOf_eq_prime_pow (n:=10) (p:=2)
      (by intro h; have q := congrArg Units.val h
          exact (by decide : (25:U)^1024 ≠ 1) (by simpa [u] using q))
      (by apply Units.ext; norm_num [u]; decide)
  rw [ZMod.natCast_eq_natCast_iff,← ord]
  exact pow_eq_pow_iff_modEq.mp e'

def unitProduct (u : J → Dˣ) (x : V) : D := ∏ j, ((u j:D)^2)^x j

theorem unit_sig (e : V) (u : J → Dˣ) (h : ∀ j, rz 14 ((u j:D)^2) = 25^(e j))
    (x : V) : rz 14 (unitProduct u x) = 25 ^ dot e x := by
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

end Four
