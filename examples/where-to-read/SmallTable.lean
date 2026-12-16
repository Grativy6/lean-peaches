import Tickets
import PlainPrice

/-! Evaluate the general formulas on a short stretch with certified primes. -/
namespace PrimeWorkshop.Column
open Handle

def finiteNext (s : ℕ) :=
  let P := (Finset.Ioc s 29).filter Nat.Prime
  if h : P.Nonempty then P.min' h else 0

theorem small_next {s : ℕ} (le : s < 29) : next s = finiteNext s := by
  let P := (Finset.Ioc s 29).filter Nat.Prime
  have h : P.Nonempty := ⟨29,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨le,le_rfl⟩,by norm_num⟩⟩
  have mem : next s ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_Ioc.mpr ⟨(after s).1,soon le (by norm_num)⟩,(after s).2⟩
  have earlier := Finset.mem_filter.mp (P.min'_mem h)
  have eq : finiteNext s = P.min' h := by unfold finiteNext;exact dite_eq_left h
  rw [eq]
  exact Nat.le_antisymm (soon (Finset.mem_Ioc.mp earlier.1).1 earlier.2) (Finset.min'_le _ _ mem)

def finiteLimit (s : ℕ) := min (finiteNext s + s - 2) (finiteNext (finiteNext s) - 1)

theorem small_limit {s : ℕ} (le : s ≤ 19) : limit s = finiteLimit s := by
  have sm := small_next (by omega : s < 29)
  have t := soon (by omega : s < 23) (by norm_num)
  rw [limit,small_next (by omega : next s < 29),sm]
  rfl

theorem greedy_endpoints :
    front 0 = 1 ∧ front 1 = 2 ∧ front 2 = 4 ∧ front 3 = 7 ∧
    front 4 = 13 ∧ front 5 = 19 ∧ front 6 = 29 := by
  have step (s t : ℕ) (h : front s = t) (lo : t ≤ 19) :
      front (s+1) = finiteLimit t + 1 := by rw [front,h,small_limit lo]
  have a : front 1 = 2 := (step 0 1 rfl (by decide)).trans (by decide +kernel)
  have b : front 2 = 4 := (step 1 2 a (by decide)).trans (by decide +kernel)
  have c : front 3 = 7 := (step 2 4 b (by decide)).trans (by decide +kernel)
  have d : front 4 = 13 := (step 3 7 c (by decide)).trans (by decide +kernel)
  have e : front 5 = 19 := (step 4 13 d (by decide)).trans (by decide +kernel)
  exact ⟨rfl,a,b,c,d,e,(step 5 19 e (by decide)).trans (by decide +kernel)⟩

theorem boundaries : front 5 = 19 ∧ front 6 = 29 := greedy_endpoints.2.2.2.2.2

theorem at23 {b : ℕ} : visible 23 b ↔ 6 ≤ b := by
  rw [visible_price]
  constructor
  · intro h
    by_contra! lt
    have low := grows.monotone (by omega : b ≤ 5)
    rw [boundaries.1] at low
    omega
  intro le
  exact lt_of_lt_of_le (by rw [boundaries.2];decide : 23 < front 6) (grows.monotone le)

theorem counts :
    Nat.primeCounting 17 = 7 ∧ Nat.primeCounting 19 = 8 ∧ Nat.primeCounting 23 = 9 := by
  simp only [←Nat.primesLE_card_eq_primeCounting]
  decide +kernel

theorem prices23 (b : ℕ) :
    (price raw 23 b ↔ 23 ≤ b) ∧ (price gain 23 b ↔ 23 ≤ b) ∧
    (price hit 23 b ↔ 10 ≤ b) ∧ (price readPrime 23 b ↔ 10 ≤ b) ∧
    (blind 23 b ↔ 9 ≤ b) ∧ (byGap 23 b ↔ 9 ≤ b) ∧ (visible 23 b ↔ 6 ≤ b) := by
  rw [raw_price,gain_price,read_price (by decide),hit_price (by decide),
    blind_price (by decide),by_gap_price (by decide),at23,counts.2.2]
  simp

#print axioms prices23
end PrimeWorkshop.Column
