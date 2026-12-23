import OddPrice

noncomputable section
namespace Stripes.Flow
open Density Frequency Window.Settling

variable {k a i p q d m : ℕ}

def Ceiling (k m p : ℕ) : Prop :=
  ∀ d, d ≤ p → ∀ a < 2^d, symbol k a d ≤ m

theorem bit_bound (k : ℕ) (lo : a < 2^d) : symbol k a d ≤ d := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at lo
    rw [show a=0 by omega]
    exact ((symbol_zero (by decide : 0 < 2^0)).mpr ⟨Nat.zero_le k,(root_values k).1⟩).le
  | succ n ih =>
    rw [pow_succ] at lo
    by_cases left : a < 2^n
    · have := ih left
      have := balance k left
      omega
    · have small : a-2^n < 2^n := by omega
      have := ih small
      have h := balance k small
      rw [Nat.sub_add_cancel (by omega : 2^n ≤ a)] at h
      omega

theorem no_increase_left (k : ℕ) (early : 4 ≤ p) (lo : a < 2^p) (le : p ≤ d) :
    symbol k a d ≤ symbol k a p := by
  induction d,le using Nat.le_induction with
  | base => exact le_refl _
  | succ n ge ih =>
    have low := lo.trans_le (Nat.pow_le_pow_right (by decide) ge)
    have := positive_right low (early.trans ge) k
    have := balance k low
    omega

theorem next_safe (prev : Ceiling k m p) (early : 4 ≤ p) (tallEnough : 3 ≤ m)
    (size : k < 2^p ∨ (m+1)*q < 2^p) : NoEvent k (m+1) q := by
  by_contra bad
  obtain ⟨d,a,start,lim,none,event⟩ := earliest bad
  have tall := event.2.2.1
  have lo := event.1
  have large : 2^p ≤ a := by
    by_contra! low
    rcases le_total d p with h|h
    · have := prev d h a lo
      omega
    · have := (no_increase_left k early low h).trans (prev p le_rfl a low)
      omega
  have zero := event.2.2.2
  have paid := (symbol_zero (k:=k) (by rw [pow_succ];omega : a < 2^(d+1))).mp zero
  have hit := charge (by rw [pow_succ];omega : a < 2^(d+1)) paid
  have le := (keep_left k lo start).2
  have eq := paid_level_cap lo paid.1
  have cap : 3 ≤ m+1 := by omega
  have bill := price_cap (t:=m+1) (fun b h => (prev 4 early b h).trans (Nat.le_succ _))
    cap start none a lo
  have inside := paid.1
  have room := Nat.mul_le_mul_left (m+1) (show d+1 ≤ q from lim)
  rw [Nat.mul_succ] at room
  omega

theorem step_up (prev : Ceiling k m p) (early : 4 ≤ p) (large : 3 ≤ m)
    (size : k < 2^p ∨ (m+1)*q < 2^p) : Ceiling k (m+1) q := by
  intro d le a lo
  by_cases small : d ≤ p
  · exact (prev d small a lo).trans (Nat.le_succ _)
  · have safe := previous (next_safe prev early large size) le
    exact (price_cap (fun b h => (prev 4 early b h).trans (Nat.le_succ _))
      (by omega) (by omega) safe a lo).1

theorem local_ceiling (prev : Ceiling k m p) (early : 4 ≤ p) (large : 3 ≤ m)
    (lo : a < 2^d) (past : 4 ≤ d)
    (size : k < 2^p ∨ (m+1)*(d+1) < 2^p) : loss (cleared k) a d ≤ m := by
  have h := step_up prev early large size d (Nat.le_succ _) a lo
  have no := next_safe prev early large size d a past (Nat.lt_succ_self d)
  have l : symbol k a d=m+1 → 0 < symbol k a (d+1) := by
    intro eq
    by_contra! bad
    exact no ⟨lo,Nat.zero_le _,eq.ge,Nat.eq_zero_of_le_zero bad⟩
  have r := positive_right lo past k
  have := balance k lo
  omega

theorem initial_six (k : ℕ) : Ceiling k 6 6 :=
  fun _ le _ lo => (bit_bound k lo).trans le

theorem at_sixtythree (k : ℕ) : Ceiling k 8 63 := by
  have first : Ceiling k 7 9 :=
    step_up (initial_six k) (by decide) (by decide) (Or.inr (by decide))
  exact step_up first (by decide) (by decide) (Or.inr (by decide))

theorem any_allowance (k : ℕ) (lo : a < 2^d) (depth : d < 1024819115206086200) :
    loss (cleared k) a d ≤ 8 := by
  by_cases early : d < 4
  · have := bit_bound k lo
    have := balance k lo
    omega
  exact local_ceiling (at_sixtythree k) (by decide) (by decide) lo (by omega)
    (Or.inr (by omega))

theorem triple_ceiling (check : LocalChecks k) :
    Ceiling k 3 1574122160956548404565 := by
  intro d le a lo
  by_cases short : d < 4
  · exact (bit_bound k lo).trans (by omega)
  have safe : NoTriple k d := by
    by_contra bad
    obtain ⟨i,b,st,lt,none,event⟩ := earliest bad
    have := first_cost check st none event
    omega
  exact (before_first check (by omega) safe a lo).1

end Stripes.Flow
