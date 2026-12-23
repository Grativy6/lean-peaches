import FlowCharge

noncomputable section
namespace Stripes.Flow
open Density Frequency Phase Window.Settling Window.Roots
open scoped Classical

variable {k a d i p t : ℕ}

def NoEvent (k t d : ℕ) : Prop :=
  ∀ i a, 4 ≤ i → i < d → ¬ Event k 0 t a i

abbrev NoTriple (k d : ℕ) := NoEvent k 3 d

theorem previous (safe : NoEvent k t d) (le : i ≤ d) : NoEvent k t i :=
  fun n a start hi => safe n a start (hi.trans_le le)

theorem paid_level_cap (lo : a < 2^d) (fits : a ≤ k) :
    surplus k a d = symbol k a d := by
  have flow := symbol_eq (k:=k) lo
  rw [samples,ite_eq_left fits] at flow
  unfold surplus
  omega

theorem rise (lo : a < 2^d) (start : 4 ≤ d)
    (cap : symbol k a d ≤ t) (no : ¬Event k 0 t a d) :
    symbol k a (d+1) ≤ t ∧ symbol k (a+2^d) (d+1) ≤ t ∧
    price k a (d+1) ≤ price k a d+t ∧
    price k (a+2^d) (d+1) ≤ price k a d+t := by
  have flow := balance k lo
  have right := positive_right lo start k
  have left : symbol k a d=t → 0 < symbol k a (d+1) := by
    intro full
    by_contra! bad
    exact no ⟨lo,Nat.zero_le _,full.ge,Nat.eq_zero_of_le_zero bad⟩
  refine ⟨by omega,by omega,?_⟩
  have room := budget k lo
  dsimp only at room
  split at room
  · rename_i zero
    have small : surplus k a d ≤ symbol k a d := by
      have eq := symbol_eq (k:=k) lo
      unfold samples at eq
      unfold surplus
      split at eq <;> omega
    omega
  · rename_i has
    have big := (Nat.le_div_iff_mul_le (Nat.two_pow_pos d)).mp
      (show 1 ≤ (k-a)/2^d from Nat.one_le_iff_ne_zero.mpr has)
    rw [one_mul] at big
    have := Nat.two_pow_pos d
    rw [paid_level_cap lo (by omega : a ≤ k),
        paid_level_cap (by rw [pow_succ];omega : a < 2^(d+1)) (by omega : a ≤ k),
        paid_level_cap (by rw [pow_succ];omega : a+2^d < 2^(d+1)) (by omega : a+2^d ≤ k)] at room
    omega

theorem price_cap (initial : ∀ a < 2^4, symbol k a 4 ≤ t) (fit : 3 ≤ t)
    (start : 4 ≤ d) (safe : NoEvent k t d) :
    ∀ a < 2^d, symbol k a d ≤ t ∧ price k a d ≤ vf k + t*d := by
  induction d,start using Nat.le_induction with
  | base =>
    intro a lo
    refine ⟨initial a lo,?_⟩
    have h := (growth k lo).2
    rw [show tri 4=10 by decide] at h
    omega
  | succ n ge ih =>
    intro a lo
    rw [pow_succ] at lo
    rw [Nat.mul_succ]
    have get (x : ℕ) (h : x < 2^n) := ih (previous safe (Nat.le_succ _)) x h
    have go (x : ℕ) (h : x < 2^n) :=
      rise h ge (get x h).1 (safe _ _ ge (Nat.lt_succ_self _))
    by_cases l : a < 2^n
    · have := (get a l).2
      have f := go _ l
      omega
    · have b : a-2^n < 2^n := by omega
      have := (get _ b).2
      have f := go _ b
      rw [Nat.sub_add_cancel (by omega : 2^n ≤ a)] at f
      omega

theorem before_first (check : LocalChecks k) (start : 4 ≤ d) (safe : NoTriple k d) :
    ∀ a < 2^d, symbol k a d ≤ 3 ∧ price k a d ≤ vf k + 3*d :=
  price_cap (fun _ low => (evidence check).ceiling low (Or.inr (by decide))) (by decide) start safe

theorem first_cost (check : LocalChecks k) (start : 4 ≤ d) (none : NoTriple k d)
    (event : Event k 0 3 a d) :
    symbol k a d=3 ∧ 2^72 ≤ a ∧ a ≤ k ∧ a ≤ 3*(d+1) := by
  have cap := before_first check start none a event.1
  have three := le_antisymm cap.1 event.2.2.1
  have lo := event.1
  have zero := event.2.2.2
  have big : 2^72 ≤ a := by
    by_contra! short
    by_cases top : d < 80
    · have := (check.triple _ _ lo short top three).1
      omega
    · have := (evidence check).after_end _ short (by omega : 80 ≤ d)
      omega
  have paid := (symbol_zero (k:=k) (by rw [pow_succ];omega : a < 2^(d+1))).mp zero
  have cost := charge (by rw [pow_succ];omega : a < 2^(d+1)) paid
  have le := (keep_left k lo start).2
  have eq := paid_level_cap lo paid.1
  exact ⟨three,big,paid.1,by omega⟩

theorem safe_split (check : LocalChecks k) (lo : a < 2^d) (safe : NoTriple k (d+1)) :
    loss (cleared k) a d=0 ∨ loss (cleared k) a d=2 := by
  have flow := balance k lo
  by_cases early : d < 6
  · have := check.shallow _ _ lo early
    omega
  have past : 4 ≤ d := by omega
  have pos := positive_right lo past k
  have cap := (before_first check past (previous safe (Nat.le_succ _)) a lo).1
  have left : symbol k a d=3 → 0 < symbol k a (d+1) := by
    intro three
    by_contra! bad
    exact safe _ _ past (Nat.lt_succ_self _) ⟨lo,Nat.zero_le _,three.ge,Nat.eq_zero_of_le_zero bad⟩
  have step := loss_zero_or_two_le (cleared k) a d
  dsimp only at step
  unfold loss at *
  omega

theorem safe_even (check : LocalChecks k) (safe : NoTriple k (horizon k)) :
    Even (k-(places k).card) := by
  have all (n a d : ℕ) (lo : a < 2^d) (endAt : d+n ≤ horizon k) :
      Even (lost (cleared k) a d n) := by
    induction n generalizing a d with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      have l := ih a (d+1) (by rw [pow_succ];omega) (by omega)
      have r := ih (a+2^d) (d+1) (by rw [pow_succ];omega) (by omega)
      have first := safe_split check lo (previous safe (by omega))
      rw [lost]
      apply Even.add _ r
      apply Even.add _ l
      rw [Nat.even_iff]
      omega
  have eq := total_loss k
  rw [show k-(places k).card=lost (cleared k) 0 0 (horizon k) by omega]
  exact all _ _ _ (by decide) (by omega)

end Stripes.Flow
