import Digits

/-! The prime table is checked once. A fixed roster must supply an
at-least-as-wide support for every prime, including those not in it. -/
namespace PrimeWorkshop.Frontier

def primes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,
   59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,
   137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,
   227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,
   313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,
   419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,
   509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,
   617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,
   727,733,739,743,751,757,761,769,773,787,797,809,811]

def trial (n : ℕ) : Bool := decide (2 ≤ n) &&
  ([2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28] : List ℕ).all fun d => n ≤ d || n % d != 0

theorem trial_iff {n : ℕ} (le : n ≤ 820) : trial n = true ↔ Nat.Prime n := by
  let tests : List ℕ := [2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28]
  change (decide (2 ≤ n) && tests.all (fun d => decide (n ≤ d) || n % d != 0)) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
    bne_iff_ne]
  constructor
  · rintro ⟨lo,ok⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨lo,?_⟩
    intro d hd small
    have top : Nat.sqrt n < 29 := Nat.sqrt_lt.mpr (by omega)
    have member : ∀ x : Fin 29, 2 ≤ x.val → x.val ∈ tests := by unfold tests;decide +kernel
    have lt := Nat.sqrt_lt_self lo
    rw [Nat.dvd_iff_mod_eq_zero]
    exact (ok d (member ⟨d,by omega⟩ hd)).resolve_left (by omega)
  intro prime
  refine ⟨prime.two_le,?_⟩
  intro d hd
  have all : ∀ d ∈ tests, 2 ≤ d := by unfold tests;decide
  exact or_iff_not_imp_right.mpr fun h =>
    (((prime.dvd_iff_eq (by have := all d hd;omega)).mp (Nat.dvd_of_mod_eq_zero (not_not.mp h)))).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem table : (List.range 821).filter trial = primes := by decide +kernel

theorem prime_mem (p : ℕ) : p ∈ primes ↔ Nat.Prime p ∧ p ≤ 820 := by
  rw [←table,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨lo,ok⟩
    exact ⟨(trial_iff (by omega)).mp ok,by omega⟩
  rintro ⟨prime,le⟩
  exact ⟨by omega,(trial_iff le).mpr prime⟩

def dominates (n : ℕ) (ps : List ℕ) :=
  let marks := ps.map (marked n)
  decide (ps ≠ []) && ps.all (fun q => primes.contains q) &&
    primes.all fun p => n < p || marks.any fun y => (marked n p &&& y) == y

theorem domination {n : ℕ} {ps : List ℕ} (boundN : n ≤ 820)
    (check : dominates n ps = true) : reduction n ps.toFinset := by
  simp only [dominates,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,Bool.or_eq_true,decide_eq_true_eq,
    List.any_eq_true,beq_iff_eq,List.mem_map] at check
  obtain ⟨⟨hne,validP⟩,ok⟩ := check
  intro p prime
  by_cases low : n < p
  · obtain ⟨q,mem⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨q,List.mem_toFinset.mpr mem,((prime_mem _).mp (validP _ mem)).1,
      fun i inside dvd => (low.not_ge (bound prime inside.2.le dvd)).elim⟩
  obtain ⟨_,⟨q,mem,rfl⟩,eq⟩ := (ok p ((prime_mem _).mpr ⟨prime,by omega⟩)).resolve_left low
  have pq := ((prime_mem _).mp (validP _ mem)).1
  refine ⟨q,List.mem_toFinset.mpr mem,pq,?_⟩
  intro i _ dvd
  by_contra fail
  have mark := (marked_iff boundN pq i).mpr fail
  have h := congrArg (fun r => Nat.testBit r i) eq
  simp only [Nat.testBit_and,mark,Bool.and_true] at h
  exact (marked_iff boundN prime i).mp h dvd

end PrimeWorkshop.Frontier
