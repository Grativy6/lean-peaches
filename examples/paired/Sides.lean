import examples.paired.Trace
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Which single original side can detect whether a given modulus
divides the factor canceled from a positive fraction?
The test is one divisibility bit, chosen from the reduced pair alone. -/
namespace Peaches.Sides

def Reads (m u : ℕ) : Prop := ∀ c : ℕ, 0 < c → (m ∣ u*c ↔ m ∣ c)

/-- A common prime supplies a specific false positive: c = m / p. -/
theorem reads_iff {m u : ℕ} (hm : 0 < m) : Reads m u ↔ Nat.Coprime m u := by
  constructor
  · intro works
    by_contra bad
    obtain ⟨p,hp,pm,pu⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have small : m / p < m := Nat.div_lt_self hm hp.one_lt
    have pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm pm) hp.pos
    have hit : m ∣ u * (m / p) := by
      have e := mul_dvd_mul_right pu (m / p)
      rw [Nat.mul_div_cancel' pm] at e
      exact e
    exact (not_le.mpr small) (Nat.le_of_dvd pos ((works _ pos).mp hit))
  · intro cop c _
    exact ⟨cop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h u⟩

/-- Merely knowing the side is *not* divisible by m is sufficient
for every positive side exactly at primes. -/
theorem any_nonmultiple {m : ℕ} (hm : 2 ≤ m) :
    m.Prime ↔ ∀ u : ℕ, 0 < u → ¬m ∣ u → Reads m u := by
  constructor
  · intro hp u _ h
    rw [reads_iff hp.pos]
    exact of_not_not ((mt hp.dvd_iff_not_coprime.mpr) h)
  · intro rule
    by_contra composite
    obtain ⟨u,um,hu,lt⟩ := Nat.exists_dvd_of_not_prime2 hm composite
    have pos : 0 < u := by omega
    have clean := (reads_iff (by omega : 0 < m)).mp
      (rule u pos (fun d => (not_le.mpr lt) (Nat.le_of_dvd pos d)))
    have e : m.gcd u = 1 := clean
    have eq := Nat.gcd_eq_right um
    omega

/-- Choosing a safe side from every reduced fraction works exactly
for a power of one prime, including the first power. -/
theorem one_side {m : ℕ} (hm : 2 ≤ m) :
    IsPrimePow m ↔ ∀ u v : ℕ, 0 < u → 0 < v → Nat.Coprime u v →
      Reads m u ∨ Reads m v := by
  have pos : 0 < m := by omega
  simp only [reads_iff pos]
  rw [isPrimePow_iff_unique_prime_dvd]
  constructor
  · rintro ⟨p,⟨hp,_⟩,unique⟩ u v _ _ cop
    by_contra! bad
    obtain ⟨a,pa,am,au⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad.1
    obtain ⟨b,pb,bm,bv⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad.2
    have ea := unique a ⟨pa,am⟩
    have eb := unique b ⟨pb,bm⟩
    subst a; subst b
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,au,bv⟩) cop
  · intro choose
    obtain ⟨p,hp,pm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    refine ⟨p,⟨hp,pm⟩,?_⟩
    rintro q ⟨hq,qm⟩
    by_contra neq
    have c := choose q p hq.pos hp.pos ((Nat.coprime_primes hq hp).mpr neq)
    rcases c with l|r
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,qm,dvd_refl _⟩) l
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,pm,dvd_refl _⟩) r

/-- Every modulus can be read from the two bits together. -/
theorem both {u v : ℕ} (h : Nat.Coprime u v) (c m : ℕ) :
    (m ∣ u*c ∧ m ∣ v*c) ↔ m ∣ c := by
  have e : Nat.gcd (u*c) (v*c) = c := by
    rw [Nat.gcd_mul_right, h.gcd_eq_one,one_mul]
  exact ⟨fun s => e ▸ Nat.dvd_gcd s.1 s.2,
         fun d => ⟨dvd_mul_of_dvd_right d u,dvd_mul_of_dvd_right d v⟩⟩

theorem six : ¬Reads 6 2 ∧ ¬Reads 6 3 := by
  rw [reads_iff (by decide : 0 < 6),reads_iff (by decide : 0 < 6)]
  decide

theorem four : ¬ 4 ∣ 2 ∧ ¬ Reads 4 2 ∧ Reads 4 3 := by
  rw [reads_iff (by decide : 0 < 4),reads_iff (by decide : 0 < 4)]
  decide

/-- Allow the receiver to interpret a side bit in any way whatever.
For m > 0 this still requires the same coprimality criterion. -/
theorem decoder {m u : ℕ} (hm : 0 < m) :
    (∃ f : Prop → Prop, ∀ c : ℕ, 0 < c → (f (m ∣ u*c) ↔ m ∣ c)) ↔
      Nat.Coprime m u := by
  rw [← reads_iff hm]
  constructor
  · rintro ⟨f,ok⟩ c hc
    refine ⟨fun hit => ?_,fun h => dvd_mul_of_dvd_right h _⟩
    have at_m := (ok m hm).mpr (dvd_refl _)
    have eq : (m ∣ u*m) = (m ∣ u*c) :=
      propext ⟨fun _ => hit, fun _ => dvd_mul_of_dvd_right (dvd_refl _) _⟩
    rw [eq] at at_m
    exact (ok c hc).mp at_m
  · exact fun h => ⟨id,h⟩

/-- One explicit choice for a prime. -/
theorem prime_side {p : ℕ} (hp : p.Prime) {u v : ℕ} (cop : Nat.Coprime u v) :
    Reads p (if p ∣ u then v else u) := by
  rw [reads_iff hp.pos]
  split
  · rename_i hu
    by_contra h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,hu,hp.dvd_iff_not_coprime.mpr h⟩) cop
  · rename_i hu
    exact of_not_not ((mt hp.dvd_iff_not_coprime.mpr) hu)

open Lean in
run_cmd do
  let claims := [``reads_iff,``any_nonmultiple,``one_side,``both,``six,``four,``decoder,``prime_side]
  for c in claims do
    let deps ← collectAxioms c
    for ax in deps do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{c} relies on {ax}"
    logInfo m!"{c} | {deps}"
  logInfo m!"{claims.length} named results checked."

end Peaches.Sides
