import CleanPeaches.Translation.Residue
import Mathlib.Tactic

/-! An original witness for an open verdict at a single reading.
Two retained values reduce the remaining work to finitely many prime tests. -/

namespace PrimeWorkshop.Originals
open CleanPeaches.Residue

variable {xs ys : List ℕ} {a b : ℕ} {c : Class}

theorem present (ha : a ∈ xs) : ∃ s, summarize xs = some s := by
  cases e : summarize xs with
  | none => rw [no_rows] at e; simp [e] at ha
  | some s => exact ⟨s,rfl⟩

theorem rooted (hc : summarize xs = some c) (ha : a ∈ xs) (m : ℕ) :
    m ∣ c.period ↔ ∀ x ∈ xs, x % m = a % m := by
  have equiv := agrees_iff xs m
  rw [hc] at equiv
  constructor
  · intro d
    have all := (equiv (c.base % m)).mp ⟨d,rfl⟩
    exact fun x hx => (all x hx).trans (all a ha).symm
  · intro all
    exact ((equiv _).mpr all).1

theorem shared (hc : summarize xs = some c) (ha : a ∈ xs) :
    c.base = a % c.period := by
  have eq := agrees_iff xs c.period c.base
  rw [hc] at eq
  exact ((eq.mp ⟨dvd_refl _,c.normalized⟩) a ha).symm

/-- Once any one retained source is named, every open question has a
witness differing from that very source. No inventory of pairs is needed. -/
theorem witness (hc : summarize xs = some c) (ha : a ∈ ys)
    (same : summarize ys = summarize xs) (m : ℕ) :
    ¬ m ∣ c.period ↔ ∃ x ∈ ys, x % m ≠ a % m := by
  rw [rooted (same.trans hc) ha]
  push Not
  rfl

theorem shrunk {d : Class} (hc : summarize xs = some c)
    (hd : summarize ys = some d) (sub : ys ⊆ xs) (ha : a ∈ ys) : c.period ∣ d.period := by
  rw [rooted hd ha]
  exact fun y hy => (rooted hc (sub ha) _).mp (dvd_refl _) y (sub hy)

/-- For two distinct originals a,b kept in ys, the ratio of their gap
to the full period names all outstanding questions. Each prime factor p
needs a row disagreeing with a modulo period*p. -/
theorem outstanding (hc : summarize xs = some c) (sub : ys ⊆ xs)
    (ha : a ∈ ys) (hb : b ∈ ys) (diff : a ≠ b) :
    summarize ys = summarize xs ↔
      ∀ p ∈ (gap b a / c.period).primeFactors,
        ∃ x ∈ ys, x % (c.period*p) ≠ a % (c.period*p) := by
  have pos : 0 < gap b a := by unfold gap; omega
  have hdiv : c.period ∣ gap b a :=
    (gap_iff ..).mpr ((rooted hc (sub ha) _).mp (dvd_refl _) b (sub hb))
  have hpos := Nat.pos_of_dvd_of_pos hdiv pos
  constructor
  · intro same p hp
    apply (witness hc ha same _).mp
    intro dvd
    have eq : c.period*p ∣ c.period*1 := by simpa using dvd
    exact (Nat.mem_primeFactors.mp hp).1.not_dvd_one
      ((Nat.mul_dvd_mul_iff_left hpos).mp eq)
  · intro covers
    obtain ⟨d,hd⟩ := present ha
    have divides := shrunk hc hd sub ha
    have factor : d.period ∣ gap b a :=
      (gap_iff ..).mpr ((rooted hd ha _).mp (dvd_refl _) b hb)
    have ratio : d.period / c.period = 1 := by
      by_contra ne
      obtain ⟨p,prime,pr⟩ := Nat.exists_prime_and_dvd ne
      have dv := (Nat.dvd_div_iff_mul_dvd divides).mp pr
      have notZero : gap b a / c.period ≠ 0 := by
        intro e
        have eq := Nat.div_mul_cancel hdiv
        rw [e, zero_mul] at eq
        omega
      have hp := Nat.mem_primeFactors.mpr
        ⟨prime, (Nat.dvd_div_iff_mul_dvd hdiv).mpr (dv.trans factor), notZero⟩
      obtain ⟨x,hx,neq⟩ := covers p hp
      exact neq ((rooted hd ha _).mp dv x hx)
    have period : d.period = c.period := by
      have eq := Nat.div_mul_cancel divides
      rwa [ratio, one_mul, eq_comm] at eq
    rw [hd,hc]
    exact congrArg some (Class.ext period (by rw [shared hd ha,shared hc (sub ha),period]))

/-- Dropping 1 first leaves four originals that individually resist deletion.
The original five already admit a two-row solution. -/
theorem four_or_two :
    let all := summarize [0,15,21,35,1]
    summarize [0,1] = all ∧ summarize [0,15,21,35] = all ∧
    summarize [15,21,35] ≠ all ∧ summarize [0,21,35] ≠ all ∧
    summarize [0,15,35] ≠ all ∧ summarize [0,15,21] ≠ all := by decide +kernel

end PrimeWorkshop.Originals
