import TwentyTwo

/-! The label alphabet and the number of divisor tests used to
produce a label are different prices. Charge a fixed list of divisors
of the earlier gcd, with any final computation on the resulting bits. -/
namespace PrimeWorkshop.Loop
open PrimeWorkshop.Handle
open Finset

def Reads {T : Type} (D : Finset ℕ) (f : ℕ → T) :=
  ∀ a b : ℕ, 0 < a → 0 < b → (∀ i ∈ D, i ∣ a ↔ i ∣ b) → f a = f b

def checks : Finset ℕ := {29,31,37,41}

theorem four {x : ℕ} (pos : 0 < x) :
    stamp 22 ink x = ∑ p ∈ checks.filter (· ∣ x), ink p := by
  symm
  apply sum_subset
  · intro p m
    obtain ⟨a,b⟩ := mem_filter.mp m
    have good : ∀ q ∈ checks, Nat.Prime q ∧ 23 < q := by decide +kernel
    exact (member pos).mpr ⟨⟨(good p a).1,b⟩,(good p a).2⟩
  · intro p m no
    have off : p ∉ checks := fun h => no (mem_filter.mpr ⟨h,((member pos).mp m).1.2⟩)
    simp [checks] at off
    simp [ink,off]

theorem enough_checks : Reads checks (stamp 22 ink) := by
  intro a b pa pb same
  rw [four pa,four pb]
  congr 1
  ext p
  by_cases h : p ∈ checks
  · simp [h,same p h]
  · simp [h]

variable {D : Finset ℕ} {T : Type} {f : ℕ → T}

theorem need (ok : Label 22 f) (has : Reads D f) (p q : ℕ) (pp : Nat.Prime p)
    (pq : Nat.Prime q) (big : 23 < p) (e : meets 22 p q) :
    ∃ u ∈ D, u=p ∨ u=q := by
  by_contra! no
  apply ok p q pp pq big e.1 e.2.1 e.2.2
  apply has p q pp.pos pq.pos
  intro i m
  exact ⟨fun h => ((pp.eq_one_or_self_of_dvd i h).resolve_right (no i m).1) ▸ one_dvd q,
    fun h => ((pq.eq_one_or_self_of_dvd i h).resolve_right (no i m).2) ▸ one_dvd p⟩

/-- The four displayed pairs share no vertex. A composite probe
cannot distinguish the two singleton primes in any of the pairs. -/
theorem four_needed (ok : WithTest 22 (fun w => f (prior w))) (has : Reads D f) :
    4 ≤ D.card := by
  have hit := need (before_needed ok) has
  obtain ⟨a,ma,ha⟩ := hit 29 43 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b,mb,hb⟩ := hit 31 47 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c,mc,hc⟩ := hit 37 59 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v,mv,hv⟩ := hit 41 61 (by decide) (by decide) (by decide) (by decide)
  have sub : ({a,b,c,v} : Finset ℕ) ⊆ D :=
    insert_subset ma (insert_subset mb (insert_subset mc (singleton_subset_iff.mpr mv)))
  have size : ({a,b,c,v} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    all_goals simp; omega
  exact size ▸ card_le_card sub

#print axioms enough_checks
#print axioms four_needed
end PrimeWorkshop.Loop
