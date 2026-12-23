import ThinLevel

noncomputable section
namespace Stripes.Parity
open Polynomial Window.Settling Window.Roots

theorem parity_at_frontier {P : ℤ[X]} {k : ℕ} {S : ℕ → ℕ → ℕ}
    (e : Evidence P k S) {n : ℕ} (endAt : Thin P n)
    (limit : k < 2^72 ∨ n ≤ 2^64 + 1) :
    degree2 P % 2 = (points P).card % 2 := by
  have go (b a d : ℕ) (total : d+b=n) (small : a < 2^d) :
      degree2 (onDisk a d P) % 2 = (points (onDisk a d P)).card % 2 := by
    induction b generalizing a d with
    | zero =>
      have same : d=n := by omega
      rw [same] at small ⊢
      rw [exact_at_one (endAt a small)]
    | succ b ih =>
      have h := e.pair_only small (by omega)
      dsimp only at h
      have l := ih a (d+1) (by omega) (by rw [pow_succ];omega)
      have r := ih (a+2^d) (d+1) (by omega) (by rw [pow_succ];omega)
      rw [exact_step]
      simp only [nesting,mul_zero,add_zero,mul_one]
      omega
  simpa [onDisk] using go n 0 0 (by omega) (by decide)

theorem monic_degree {P : ℤ[X]} (mon : P.Monic) : degree2 P=P.natDegree := by
  have lay : Layer P 0 P.natDegree :=
    ⟨P,by simp,(mon.map red).ne_zero,mon.natDegree_map red⟩
  exact lay.degree

/-- A conditional bridge. Evidence contains the symbol identity,
    the height estimate and the three checks described in PARITY.md.
    This theorem takes those hypotheses explicitly. -/
theorem even_when_simple {k : ℕ} {S : ℕ → ℕ → ℕ}
    (e : Evidence (cleared k) k S) (small : k < 2^72)
    (simple : ∀ z : D, aeval z (cleared k) = 0 → aeval z (cleared k).derivative ≠ 0) :
    Even (k - (places k).card) := by
  obtain ⟨n,thin⟩ := eventually_thin simple
  have equal := parity_at_frontier e thin (Or.inl small)
  rw [monic_degree (cleared_degree k).1,(cleared_degree k).2] at equal
  change k%2 = (places k).card%2 at equal
  rw [Nat.even_iff]
  omega

/-- For the same finite certificate assumptions, an odd answer below
    the allowance cutoff requires a multiple root in the binary integers. -/
theorem odd_requires_multiple {k : ℕ} {S : ℕ → ℕ → ℕ}
    (e : Evidence (cleared k) k S) (small : k < 2^72)
    (odd : Odd (k-(places k).card)) :
    ∃ z ∈ places k, aeval z (cleared k).derivative=0 := by
  by_contra no
  have simple : ∀ z : D, aeval z (cleared k) = 0 → aeval z (cleared k).derivative ≠ 0 :=
    fun z zero bad => no ⟨z,(places_iff k z).mpr zero,bad⟩
  exact (Nat.not_even_iff_odd.mpr odd) (even_when_simple e small simple)

end Stripes.Parity
