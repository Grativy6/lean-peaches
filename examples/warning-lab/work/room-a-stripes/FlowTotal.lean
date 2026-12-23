import FlowCharge

noncomputable section
namespace Stripes.Flow
open Density Frequency Phase Window.Settling Window.Roots Finset
open scoped Classical

variable {k a i d n p q A : ℕ}

def level (d : ℕ) (f : ℕ → ℕ) := ∑ a ∈ range (2^d), f a

def pool (k A d : ℕ) := level d (fun a => stake k A a d)

def spent (k d : ℕ) := lost (cleared k) 0 0 d

theorem level_step (d : ℕ) (f : ℕ → ℕ) :
    level (d+1) f = level d (fun a => f a+f (a+2^d)) := by
  unfold level
  rw [pow_succ,mul_two,sum_range_add,sum_add_distrib]
  simp [add_comm]

theorem spent_step (k d : ℕ) :
    spent k (d+1)=spent k d + level d (fun a => loss (cleared k) a d) := by
  rw [spent,spent,cut_level]
  simp [level,lost]

theorem paid_level (k : ℕ) (old : 4 ≤ d) (limit : A ≤ 2^d) :
    spent k (d+1)+2*pool k A (d+1) ≤
      spent k d+2*pool k A d+2*(current k A 2 d).card := by
  have eq := sum_le_sum (s:=range (2^d)) (fun i hi => pay_two k (mem_range.mp hi) old limit)
  simp only [sum_add_distrib,← mul_sum] at eq
  rw [spent_step,pool,level_step,pool,current,card_filter]
  simp only [level,sum_add_distrib]
  omega

theorem total_cost (k : ℕ) (old : 4 ≤ p) (later : p ≤ q) (limit : A ≤ 2^p) :
    spent k q+2*pool k A q ≤
      spent k p+2*pool k A p+2*(events k A 2 p q).card := by
  induction q,later using Nat.le_induction with
  | base => simp [events_start]
  | succ d ge ih =>
    have pay := paid_level k (old.trans ge)
      (limit.trans (Nat.pow_le_pow_right (by decide) ge))
    rw [events_step k A (by decide) old ge]
    omega

theorem frontier (k : ℕ) (old : 4 ≤ p) (later : p ≤ q) :
    spent k q ≤ spent k p +
      2*(level p (fun a => symbol k a p-2)+(events k 0 2 p q).card) := by
  have eq := total_cost k old later (Nat.zero_le _)
  have init : pool k 0 p=level p (fun a => symbol k a p-2) := by simp [pool,stake]
  rw [init] at eq
  omega

theorem remaining (k d : ℕ) :
    spent k d + level d (fun a => size k a d) = k := by
  induction d with
  | zero =>
    simpa [spent,lost,level,size,disk,onDisk] using
      (Parity.monic_degree (cleared_degree k).1).trans (cleared_degree k).2
  | succ d ih =>
    apply Eq.trans _ ih
    rw [spent_step,level_step,add_assoc]
    simp only [level,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro a _
    have le := Stripes.split (cleared k) a d
    unfold size disk loss
    omega

/-- At a fixed level the number of zero-index disks is exactly the
    loss already incurred, plus one and all excess over one. -/
theorem weak_eq (k d : ℕ) :
    (weakSet k d).card = spent k d + pool k (2^d) d + 1 := by
  have eq (a : ℕ) (lo : a < 2^d) :
      stake k (2^d) a d+samples k a d=size k a d + (if weak k a d then 1 else 0) := by
    have h := symbol_eq (k:=k) lo
    rw [stake,ite_eq_left lo,← symbol_zero lo]
    split <;> omega
  have sum := sum_congr (s₁:=range (2^d)) rfl (fun i hi => eq i (mem_range.mp hi))
  rw [sum_add_distrib,sum_add_distrib,sample_total] at sum
  have total := remaining k d
  rw [weakSet,card_filter,pool,level]
  simp only [level] at total ⊢
  omega

theorem cost_at_depth (k : ℕ) (old : 4 ≤ p) (later : p ≤ q) :
    spent k q + spent k p + 2 ≤
      2*(weakSet k p).card + 2*(events k (2^p) 2 p q).card := by
  have h := total_cost k old later (le_refl (2^p))
  rw [weak_eq]
  omega

theorem large_loss (k : ℕ) (large : 64 < p) (later : p ≤ q) :
    spent k q + spent k p ≤ bill p + 2*(events k (2^p) 2 p q).card := by
  obtain ⟨pos,low,le,_⟩ := big p large
  have h := cost_at_depth k (by omega : 4 ≤ p) later
  have w := weak_refined k p _ pos low
  have c := rich_bound k (2*Nat.clog 2 p)
  unfold bill
  rw [tri] at w c
  have eq : (2 * Nat.clog 2 p)*(2 * Nat.clog 2 p+1) =
      4*(Nat.clog 2 p)^2+2*Nat.clog 2 p := by ring
  omega

theorem deficit_charge (k : ℕ) (large : 64 < p) :
    k-(places k).card + spent k p ≤
      bill p + 2*(events k (2^p) 2 p (max p (horizon k))).card := by
  have h := large_loss k large (le_max_left p (horizon k))
  have eq := old_deficit (le_max_right p (horizon k))
  unfold spent at *
  omega

end Stripes.Flow
