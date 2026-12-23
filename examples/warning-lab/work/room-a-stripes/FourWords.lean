import BitLift

noncomputable section
namespace Stripes.Mirror
open Finset
open scoped Classical

/-- Words of length n whose value vanishes through m digits. -/
def hitsAt (f : ℕ → ℤ) (n m : ℕ) :=
  (range (2^n)).filter fun i => (2:ℤ)^m ∣ f i

/-- The next binary digit changes the output exactly at the stated
    precision. Only a finite list of shifts is assumed. -/
def Moves (f : ℕ → ℤ) (b N : ℕ) : Prop :=
  ∀ n < N, ∀ i < 2^n, OrderTwo (n+b) (f (i+2^n)-f i)

variable {f g : ℕ → ℤ} {b n N q : ℕ}

theorem pair_sum (f : ℕ → ℤ) (n q : ℕ) :
    (hitsAt f (n+1) q).card =
      ∑ i ∈ range (2^n), ((if (2:ℤ)^q ∣ f i then 1 else 0) +
        (if (2:ℤ)^q ∣ f (i+2^n) then 1 else 0)) := by
  rw [hitsAt,card_filter,pow_succ,mul_two,sum_range_add,sum_add_distrib]
  simp [add_comm]

theorem double_count (step : Moves f b N) (low : n < N) (price : q ≤ n+b) :
    (hitsAt f (n+1) q).card=2*(hitsAt f n q).card := by
  rw [pair_sum,hitsAt,card_filter,mul_sum]
  apply sum_congr rfl
  intro i hi
  have change := dvd_trans (pow_dvd_pow (2:ℤ) price) (step n low i (mem_range.mp hi)).lower
  have same : (2:ℤ)^q ∣ f (i+2^n) ↔ (2:ℤ)^q ∣ f i := by
    constructor
    · intro h
      simpa using dvd_sub h change
    · intro h
      simpa using dvd_add change h
  rw [if_congr same rfl rfl,two_mul]

theorem one_count (step : Moves f b N) (low : n < N) :
    (hitsAt f (n+1) (n+b+1)).card=(hitsAt f n (n+b)).card := by
  rw [pair_sum,hitsAt,card_filter]
  apply sum_congr rfl
  intro i hi
  have jump := step n low i (mem_range.mp hi)
  have same : (2:ℤ)^(n+b) ∣ f (i+2^n) ↔ (2:ℤ)^(n+b) ∣ f i := by
    constructor
    · intro h
      simpa using dvd_sub h jump.lower
    · intro h
      simpa using dvd_add jump.lower h
  by_cases ok : (2:ℤ)^(n+b) ∣ f i
  · rw [ite_eq_left ok]
    by_cases a : (2:ℤ)^(n+b+1) ∣ f i
    · have bad : ¬(2:ℤ)^(n+b+1) ∣ f (i+2^n) := fun r => jump.upper (dvd_sub r a)
      rw [ite_eq_left a,ite_eq_right bad]
    · have good := Lift.cancel_units (show OrderTwo (n+b) (f i) from ⟨ok,a⟩) jump
      rw [ite_eq_right a,ite_eq_left good]
  · have small := pow_dvd_pow (2:ℤ) (Nat.le_succ (n+b))
    have no : ¬(2:ℤ)^(n+b+1) ∣ f i := fun dv => ok (dvd_trans small dv)
    have no2 : ¬(2:ℤ)^(n+b+1) ∣ f (i+2^n) := fun dv => ok (same.mp (dvd_trans small dv))
    rw [ite_eq_right ok,ite_eq_right no,ite_eq_right no2]

theorem single_word (step : Moves f b N) (start : (2:ℤ)^b ∣ f 0) (le : n ≤ N) :
    (hitsAt f n (n+b)).card=1 := by
  induction n with
  | zero =>
    rw [hitsAt,card_filter,pow_zero,sum_range_one,zero_add,ite_eq_left start]
  | succ i ih =>
    rw [show i+1+b=i+b+1 by omega,one_count step le,ih (by omega)]

/-- On either of the two odd residues modulo four, a shift in the
    remaining bits at position n changes the slope at position n+3. -/
theorem two_words (step : Moves f 3 N) (start : (2:ℤ)^3 ∣ f 0) (lt : n < N) :
    (hitsAt f (n+1) (n+3)).card=2 := by
  rw [double_count step lt le_rfl,single_word step start lt.le]

theorem four_words (one : Moves f 3 N) (three : Moves g 3 N)
    (a : (2:ℤ)^3 ∣ f 0) (b : (2:ℤ)^3 ∣ g 0) (lt : n < N) :
    (hitsAt f (n+1) (n+3)).card+(hitsAt g (n+1) (n+3)).card=4 := by
  rw [two_words one a lt,two_words three b lt]

theorem half_regular (step : Moves f 2 N) (start : (2:ℤ)^2 ∣ f 0)
    (width : 2 ≤ q) (le : q ≤ N) :
    ((hitsAt f q q) \ (hitsAt f q (q+1))).card=2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' width
  have h : hitsAt f (n+2) (n+2+1) ⊆ hitsAt f (n+2) (n+2) := by
    intro i hi
    obtain ⟨l,t⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨l,dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) t⟩
  rw [card_sdiff_of_subset h,double_count step le (by omega),
    double_count step (by omega : n < N) le_rfl,
    single_word step start (by omega),
    show n+2+1=n+1+2 by omega,double_count step le le_rfl,
    single_word step start (by omega)]

theorem half_double (step : Moves f 2 N) (step' : Moves g 2 N)
    (a : (2:ℤ)^2 ∣ f 0) (b : (2:ℤ)^2 ∣ g 0)
    (width : 2 ≤ q) (le : q ≤ N)
    (apart : Disjoint (hitsAt f q (q+2)) (hitsAt g q (q+2)))
    (same : hitsAt g q q=hitsAt f q q) :
    ((hitsAt f q q) \ (hitsAt f q (q+2) ∪ hitsAt g q (q+2))).card=2 := by
  have sub (w : ℕ → ℤ) : hitsAt w q (q+2) ⊆ hitsAt w q q := by
    intro i hi
    obtain ⟨l,t⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨l,dvd_trans (pow_dvd_pow _ (by omega)) t⟩
  have h := union_subset (sub f) ((sub g).trans same.subset)
  rw [card_sdiff_of_subset h,card_union_of_disjoint apart,
    single_word step a le,single_word step' b le]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' width
  rw [double_count step le (by omega),double_count step (by omega : n < N) le_rfl,
    single_word step a (by omega)]

end Stripes.Mirror
