import RouteBounds

/-! A prime per distinct supplier. Products encode conjunction within a
route. Keep the alternatives separate when taking a residue reading. -/

namespace PrimeWorkshop.PrimeRoutes
open RouteBounds
abbrev Route := Finset ℕ

def code (p : Route) : ℕ := p.prod id
def valid (p : Route) : Prop := ∀ x ∈ p, Nat.Prime x

variable {p q : Route} {x : ℕ}

theorem named (hp : valid p) (prime : Nat.Prime x) : x ∣ code p ↔ x ∈ p := by
  constructor
  · intro d
    obtain ⟨y,hy,div⟩ := ((Nat.prime_iff.mp prime).dvd_finsetProd_iff id).mp d
    have eq := ((hp _ hy).dvd_iff_eq prime.ne_one).mp div
    exact eq ▸ hy
  exact Finset.dvd_prod_of_mem id

theorem subset_iff (hp : valid p) (hq : valid q) :
    p ⊆ q ↔ code p ∣ code q := by
  constructor
  · exact Finset.prod_dvd_prod_of_subset p q id
  intro le i hi
  exact (named hq (hp i hi)).mp (((named hp (hp i hi)).mpr hi).trans le)

theorem faithful (hp : valid p) (hq : valid q) : code p = code q ↔ p = q := by
  constructor
  · intro same
    exact Finset.Subset.antisymm ((subset_iff hp hq).mpr (dvd_of_eq same))
      ((subset_iff hq hp).mpr (dvd_of_eq same.symm))
  exact congrArg code

/-- A departure set misses a route exactly when the two codes are coprime. -/
theorem survives (hp : valid p) (hq : valid q) :
    Disjoint p q ↔ Nat.gcd (code p) (code q) = 1 := by
  rw [Finset.disjoint_left]
  constructor
  · intro dis
    by_contra ne
    obtain ⟨r,pr,d⟩ := Nat.exists_prime_and_dvd ne
    exact dis ((named hp pr).mp (d.trans (Nat.gcd_dvd_left ..)))
      ((named hq pr).mp (d.trans (Nat.gcd_dvd_right ..)))
  intro eq i hi hj
  have pr := hp i hi
  have d := Nat.dvd_gcd ((named hp pr).mpr hi) ((named hq pr).mpr hj)
  exact pr.not_dvd_one (by rwa [eq] at d)

/-- Even the product and gcd of the alternatives together can miss the
pairing. Under losses of 2 and 3 only the first pair of alternatives survives. -/
theorem crossed :
    6*35 = 10*21 ∧ Nat.gcd 6 35 = Nat.gcd 10 21 ∧
    Nat.gcd 35 6 = 1 ∧ Nat.gcd 10 6 ≠ 1 ∧ Nat.gcd 21 6 ≠ 1 := by decide +kernel

theorem single (a : ℕ) (prime : a.Prime) :
    (Nat.gcd 6 a = 1 ∨ Nat.gcd 35 a = 1) ∧
    (Nat.gcd 10 a = 1 ∨ Nat.gcd 21 a = 1) := by
  have common (x y : ℕ) (h : Nat.gcd x y = 1) :
      Nat.gcd x a = 1 ∨ Nat.gcd y a = 1 := by
    by_contra! neither
    have u := (prime.dvd_iff_eq neither.1).mp (Nat.gcd_dvd_right x a)
    have v := (prime.dvd_iff_eq neither.2).mp (Nat.gcd_dvd_right y a)
    have d : a ∣ Nat.gcd x y :=
      Nat.dvd_gcd (by simpa only [←u] using Nat.gcd_dvd_left x a)
        (by simpa only [←v] using Nat.gcd_dvd_left y a)
    exact prime.not_dvd_one (by rwa [h] at d)
  exact ⟨common 6 35 (by decide),common 10 21 (by decide)⟩

end PrimeWorkshop.PrimeRoutes
