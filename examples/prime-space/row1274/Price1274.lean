import High4
import High5
import High6
import Required

namespace PrimeWorkshop.Second
open Finset
open Growth (serves legal)

def price : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 6
  | 4 => 8
  | 5 => 11
  | 6 => 15
  | _+7 => 20

theorem sound (k : ℕ) : serves 1274 k (best k) := by
  match k with
  | 0 => exact hit0
  | 1 => exact hit1
  | 2 => exact hit2
  | 3 => exact hit3
  | 4 => exact hit4
  | 5 => exact hit5
  | 6 => exact hit6
  | _+7 => exact entire _

theorem size (k : ℕ) : (best k).card = price k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +kernel
  | _+7 => change full.card = 20; decide +kernel

theorem minimum {D : Pack} {k : ℕ} (ok : serves 1274 k D) : price k ≤ D.card := by
  match k with
  | 0 => exact floor0 ok
  | 1 => exact floor1 ok
  | 2 => exact (lower2 ok).1
  | 3 => exact (lower3 ok).1
  | 4 => exact (lower4 ok).1
  | 5 => exact (lower5 ok).1
  | 6 => exact lower6 ok
  | k+7 =>
    apply lower7
    exact fun I l => ok I ⟨l.1.trans (by omega),l.2⟩

theorem exact_price (k b : ℕ) : (∃ D : Pack, serves 1274 k D ∧ D.card ≤ b) ↔ price k ≤ b :=
  ⟨fun ⟨_,h,c⟩ => (minimum h).trans c,
    fun h => ⟨best k,sound k,(size k).le.trans h⟩⟩

def growing (D : ℕ → Pack) := Monotone D ∧ ∀ k, serves 1274 k (D k)
def pays (D : ℕ → Pack) (k : ℕ) := price k < (D k).card

theorem clash {D : ℕ → Pack} (ok : growing D) :
    (pays D 2 ∨ pays D 4) ∧ (pays D 3 ∨ pays D 4) ∧ (pays D 3 ∨ pays D 5) := by
  obtain ⟨a,h2⟩ := lower2 (ok.2 2)
  obtain ⟨b,h3⟩ := lower3 (ok.2 3)
  obtain ⟨c,h4⟩ := lower4 (ok.2 4)
  obtain ⟨d,h5⟩ := lower5 (ok.2 5)
  simp only [pays,price]
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    obtain ⟨p,mem,hit⟩ := h2 (by omega)
    exact disjoint_left.mp (h4 (by omega)) (ok.1 (by decide : 2 ≤ 4) hit) mem
  · by_contra! bad
    obtain ⟨p,mem,hit⟩ := h3 (by omega)
    have sub : secondOptions ⊆ firstOptions := by decide
    exact disjoint_left.mp (h4 (by omega)) (ok.1 (by decide : 3 ≤ 4) hit) (sub mem)
  · by_contra! bad
    obtain ⟨p,mem,hit⟩ := h3 (by omega)
    exact disjoint_left.mp (h5 (by omega)) (ok.1 (by decide : 3 ≤ 5) hit) mem

/-- Two adjacent prices must be exceeded. No claim that the same pair is
forced for every schedule. -/
theorem adjacent {D : ℕ → Pack} (ok : growing D) :
    (pays D 2 ∧ pays D 3) ∨ (pays D 3 ∧ pays D 4) ∨ (pays D 4 ∧ pays D 5) := by
  have := clash ok
  tauto

#print axioms exact_price
#print axioms clash
#print axioms adjacent
end PrimeWorkshop.Second
