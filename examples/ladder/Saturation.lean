import EndOptimum

/-! At a multiple of the first saving, every disjoint horizontal
edge used in the lower bound has to be tight. -/
namespace Ladder
open Mixed ExactCut

variable {xs : List ℕ} {a n k m g : ℕ}

theorem exact_pairs (ge : ∀ i, i < n → k ≤ xs.count (a+2*i) + xs.count (a+2*i+1))
    (cap : charge (segment a n) xs ≤ n*k) :
    ∀ i, i < n → xs.count (a+2*i) + xs.count (a+2*i+1) = k := by
  induction n with
  | zero => intros;omega
  | succ n ih =>
    have small (i : ℕ) (lt : i<n) := ge i (by omega)
    have before := interval a n k xs small
    have last := ge n (by omega)
    have inc : charge (fun x => x=a+2*n ∨ x=a+2*n+1 ∨ segment a n x) xs ≤
        charge (segment a (n+1)) xs := by
      apply mono
      unfold segment;intros;omega
    rw [split_count,split_count] at inc <;> try (unfold segment;omega)
    rw [Nat.succ_mul] at cap
    intro i lt
    rcases (by omega : i=n ∨ i<n) with eq|less
    · subst i;omega
    exact ih small (by omega) i less

structure Packed (m n k : ℕ) (xs : List ℕ) : Prop where
  a : xs.count 1 = (m-3)*k
  b : xs.count (4*m) = (m-3)*k
  u : xs.count m = (2*m-5)*k
  v : xs.count (3*m+1) = (2*m-5)*k
  c : xs.count (2*m) = n*k
  d : xs.count (2*m+1) = n*k
  l : ∀ i, i<n → xs.count (m+2+2*i) + xs.count (m+2+2*i+1) = k
  h : ∀ i, i<n → xs.count (2*m+2+2*i) + xs.count (2*m+2+2*i+1) = k

theorem packing (hm : 4 ≤ m) (even : m=2*n+2) (scale : g=(2*m-5)*k)
    (c : Checks m g xs) (few : endCount m xs + k ≤ g) : Packed m n k xs := by
  have l (i : ℕ) (lt : i<n) :
      k ≤ xs.count (m+2+2*i) + xs.count (m+2+2*i+1) := by
    have w := (c.grid (m+2+2*i) (by omega) (by omega)).1
    unfold edge at w;unfold endCount at few;omega
  have h (i : ℕ) (lt : i<n) :
      k ≤ xs.count (2*m+2+2*i) + xs.count (2*m+2+2*i+1) := by
    have w := (c.grid (m+1+2*i) (by omega) (by omega)).2.1
    unfold edge at w
    rw [show m+1+2*i+m+1 = 2*m+2+2*i by omega,
      show m+1+2*i+m+2 = 2*m+2+2*i+1 by omega] at w
    unfold endCount at few;omega
  have low_sum := interval (m+2) n k xs l
  have high_sum := interval (2*m+2) n k xs h
  have L : xs.count (m-1) + charge (segment (m+2) n) xs ≤ charge (low m) xs := by
    have z : charge (fun x => x=m-1 ∨ segment (m+2) n x) xs ≤ charge (low m) xs := by
      apply mono; unfold segment low; intros;omega
    rw [split_count] at z <;> first | assumption | (unfold segment;omega)
  have H : xs.count (3*m+2) + charge (segment (2*m+2) n) xs ≤ charge (high m) xs := by
    have z : charge (fun x => x=3*m+2 ∨ segment (2*m+2) n x) xs ≤ charge (high m) xs := by
      apply mono; unfold segment high; intros;omega
    rw [split_count] at z <;> first | assumption | (unfold segment;omega)
  have mul : g+k=4*(n*k) := by
    rw [scale,←Nat.succ_mul,Nat.succ_eq_add_one,show 2*m-5+1=4*n by omega,Nat.mul_assoc]
  have aa : (m-3)*k+k=2*(n*k) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,show m-3+1=2*n by omega,Nat.mul_assoc]
  have front := c.groups.ll
  have back := c.groups.rr
  have first := c.groups.nn
  have last := c.groups.ss
  have capL := c.left
  have capH := c.right
  have missL := c.cr
  have missH := c.br
  have floor := lower hm even c
  have div : g/(2*m-5) = k := by
    rw [scale,Nat.mul_div_cancel_left _ (by omega : 0 < 2*m-5)]
  rw [div] at floor
  unfold endCount at few floor
  refine ⟨?_,?_,?_,?_,?_,?_,exact_pairs l ?_,exact_pairs h ?_⟩ <;> omega
end Ladder
