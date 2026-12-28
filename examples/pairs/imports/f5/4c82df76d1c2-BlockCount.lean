import PairEnd

namespace ReturnRoad
open PrimeWorkshop.Handle PrimeWorkshop.Column TwoMore

def start (j : ℕ) := front (3+j)

theorem step (j : ℕ) : start (j+1) = nxt (nxt (start j)) := by
  have ha : 6 ≤ start j := by
    have u := grows.monotone (by omega : 3 ≤ 3+j)
    rw [greedy_endpoints.2.2.2.1] at u
    exact (by decide : 6 ≤ 7).trans u
  have q : nxt (start j) < nxt (nxt (start j)) := (after _).1
  change PrimeWorkshop.Column.limit (start j) + 1 = nxt (nxt (start j))
  rw [pair_end ha]
  omega

theorem starts_prime (j : ℕ) : 7 ≤ start j ∧ (start j).Prime := by
  induction j with
  | zero =>
    change 7 ≤ front 3 ∧ (front 3).Prime
    rw [greedy_endpoints.2.2.2.1]
    decide
  | succ j ih =>
    rw [step]
    exact ⟨(ih.1.trans (after _).1.le).trans (after _).1.le,(after _).2⟩

theorem primesBefore (s : ℕ) : Nat.primesLE (nxt s-1) = Nat.primesLE s := by
  ext p
  simp only [Nat.mem_primesLE]
  have a : s<nxt s := (after s).1
  constructor
  · rintro ⟨le,pr⟩
    refine ⟨?_,pr⟩
    by_contra! h
    have b : nxt s ≤ p := soon h pr
    omega
  · rintro ⟨le,pr⟩
    exact ⟨by omega,pr⟩

theorem countStep {s : ℕ} (pr : s.Prime) :
    Nat.primeCounting (nxt s - 1) = Nat.primeCounting (s-1)+1 := by
  rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting,primesBefore]
  have h := pr.one_lt
  have e : Nat.primesLE s = insert s (Nat.primesLE (s-1)) := by
    ext p
    simp only [Nat.mem_primesLE,Finset.mem_insert]
    constructor
    · intro a
      by_cases eq : p=s
      · exact .inl eq
      · exact .inr ⟨by omega,a.2⟩
    · rintro (rfl|⟨le,b⟩)
      · exact ⟨le_rfl,pr⟩
      · exact ⟨by omega,b⟩
  rw [e,Finset.card_insert_of_notMem]
  rw [Nat.mem_primesLE];omega

theorem counted (j : ℕ) : Nat.primeCounting (start j - 1) = 3+2*j := by
  induction j with
  | zero =>
    change Nat.primeCounting (front 3-1) = 3
    rw [greedy_endpoints.2.2.2.1,←Nat.primesLE_card_eq_primeCounting]
    decide +kernel
  | succ j ih =>
    rw [step,countStep (show (nxt (start j)).Prime from (after _).2),
      countStep (starts_prime j).2,ih]
    omega

theorem addresses {N b : ℕ} (h : 4 ≤ N) :
    visible N b ↔ 2+Nat.primeCounting N/2 ≤ b := by
  rw [visible_price]
  have t : front 2=4 := greedy_endpoints.2.2.1
  have p : 2 ≤ Nat.primeCounting N := by
    apply le_trans _ (Nat.monotone_primeCounting h)
    rw [←Nat.primesLE_card_eq_primeCounting]; decide +kernel
  by_cases small : b<3
  · have u := grows.monotone (by omega : b ≤ 2)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤b by omega)
  change N < start j ↔ _
  constructor
  · intro le
    have q := Nat.monotone_primeCounting (show N≤start j-1 by omega)
    rw [counted] at q
    omega
  · intro le
    by_contra! high
    have q := Nat.monotone_primeCounting high
    have k := countStep (starts_prime j).2
    rw [counted,←Nat.primesLE_card_eq_primeCounting,primesBefore,
        Nat.primesLE_card_eq_primeCounting] at k
    omega

end ReturnRoad
