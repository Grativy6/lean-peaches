import FullCycle
namespace Window.PrimeBand
open Window.K Window.Growing

-- The finite flags contain only the small triangle and the powers of 2.
def resumed (p s i : ℕ) :=
  (List.range s).any fun j => decide (p∣(entry s i j).natAbs)

def runsThrough (p : ℕ) :=
  (List.range (p-1)).all fun i => decide (i=0 ∨ 2^i%p≠1%p)

def fitAll (s B : ℕ) :=
  (List.range s).all fun i => decide (i=0) ||
    (List.range s).all (fun j => decide ((entry s i j).natAbs≤B))

variable {s p i j k b B : ℕ}

theorem through_iff (p : ℕ) : runsThrough p=true ↔ Full p := by
  simp only [runsThrough,List.all_eq_true,List.mem_range,decide_eq_true_eq,Full,Nat.ModEq]
  constructor
  · intro h i pos le
    exact (h i le).resolve_left pos.ne'
  · intro h i le
    by_cases e : i=0
    · exact Or.inl e
    exact Or.inr (h i (by omega) le)

theorem resumed_iff (p s i : ℕ) :
    resumed p s i=true ↔ ∃ j < s, p∣(entry s i j).natAbs := by
  simp only [resumed,List.any_eq_true,List.mem_range,decide_eq_true_eq]

theorem fit_bound (test : fitAll s B=true) (h : 0 < i) (le : i < s) (lo : j < s) :
    (entry s i j).natAbs≤B := by
  have a := List.all_eq_true.mp test i (List.mem_range.mpr le)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at a
  exact (a.resolve_left h.ne') j lo

theorem fit_rule (prime : Nat.Prime p) (odd : Odd p) (fit : k+s+1=p)
    (near : p≤2*k+3) (test : fitAll s B=true) (large : B<p) (b : ℕ) :
    Attainable k p b ↔ ¬Full p ∨ b%(p-1)≤k := by
  rw [all_except prime odd fit near]
  refine ⟨?_,fun t => t.imp_right Or.inl⟩
  rintro (h|h|⟨j,l,h⟩)
  · exact Or.inl h
  · exact Or.inr h
  right
  by_contra! lt
  have t := Nat.mod_lt b (by have := prime.two_le;omega : 0<p-1)
  have a : 0 < p-1-b%(p-1) := by omega
  exact large.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero (never_zero a l)) h).trans
    (fit_bound test a (by omega) l))

theorem small_values :
    fitAll 1 0=true ∧ fitAll 2 2=true ∧ fitAll 3 5=true ∧
    fitAll 4 17=true ∧ fitAll 5 61=true ∧ fitAll 6 221=true := by decide +kernel

theorem two_steps (prime : Nat.Prime (k+2)) (hk : 0<k) (b : ℕ) :
    Attainable k (k+2) b ↔ ¬Full (k+2) ∨ b%(k+1)≤k :=
  fit_rule prime (prime.odd_of_ne_two (by omega)) (by omega : k+1+1=k+2)
    (by omega) small_values.1 (by omega) b

theorem three_steps (prime : Nat.Prime (k+3)) (hk : 0<k) (b : ℕ) :
    Attainable k (k+3) b ↔ ¬Full (k+3) ∨ b%(k+2)≤k :=
  fit_rule prime (prime.odd_of_ne_two (by omega)) (by omega : k+2+1=k+3)
    (by omega) small_values.2.1 (by omega) b

theorem four_steps (prime : Nat.Prime (k+4)) (hk : 2≤k) (b : ℕ) :
    Attainable k (k+4) b ↔ ¬Full (k+4) ∨ b%(k+3)≤k :=
  fit_rule prime (prime.odd_of_ne_two (by omega)) (by omega : k+3+1=k+4)
    (by omega) small_values.2.2.1 (by omega) b

theorem rule19 (b : ℕ) : Attainable 16 19 b ↔ b%18≠17 := by
  have u : Full 19 := (through_iff _).mp (by decide +kernel)
  have rule := three_steps (k:=16) (by norm_num) (by decide) b
  change Attainable 16 19 b ↔ ¬Full 19 ∨ b%18≤16 at rule
  rw [rule,or_iff_right (not_not.mpr u)]
  omega

theorem direct_hit {n : ℕ} (h : ways n 16=2^b) : b%18≠17 :=
  (rule19 _).mp ⟨n,by rw [h]⟩

end Window.PrimeBand
