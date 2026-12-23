import Ledger
import ShortBands
import OddFrontier

namespace Window.Narrow
open Window.K Window.Warning Window.Block

-- Number of unresolved residue classes encountered before the final
-- layer. Each one consumes exactly k+1 new positions.
def work (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => work k d + (active k d).length

theorem batch_size (k d : ℕ) :
    (batch k d (full k d)).length=(k+1)*(active k d).length := by
  rw [batch_rows]
  induction active k d with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp [added,Nat.add_comm]

theorem exact_queries (k d : ℕ) : (ledger k d).length=(k+1)*(work k d+1) := by
  induction d with
  | zero => simp [ledger,request,work]
  | succ d ih =>
    change (request k (sample k) (d+1)).length=_
    rw [request,List.length_append,here_full,batch_size,work]
    change (ledger k d).length+_=_
    rw [ih]
    ring

theorem work_bound {k : ℕ} (hk : 0<k) (d : ℕ) : work k d ≤ k*d := by
  induction d with
  | zero => simp [work]
  | succ d ih =>
    rw [work,Nat.mul_succ]
    exact Nat.add_le_add ih ((narrow hk d).trans (min_le_left _ _))

theorem price {k : ℕ} (hk : 0<k) (d : ℕ) :
    (ledger k d).length≤(k+1)*(k*d+1) := by
  rw [exact_queries]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (work_bound hk d) _)

theorem work_range {k : ℕ} (hk : 0<k) (d : ℕ) : work k d + 1 ≤ 2^d := by
  induction d with
  | zero => simp [work]
  | succ d ih =>
    have p := (narrow hk d).trans (min_le_right _ _)
    rw [work,pow_succ]
    omega

theorem refined {k : ℕ} (hk : 0<k) (d : ℕ) (le : k.log2 ≤ d) :
    (ledger k d).length ≤ (k+1)*(2^k.log2+k*(d-k.log2)) := by
  have p : work k d + 1 ≤ 2^k.log2+k*(d-k.log2) := by
    induction d,le using Nat.le_induction with
    | base => simpa using work_range hk k.log2
    | succ d lo ih =>
      have bound := (narrow hk d).trans (min_le_left _ _)
      rw [work,show d+1-k.log2=d-k.log2+1 by omega,Nat.mul_succ]
      omega
  rw [exact_queries]
  exact Nat.mul_le_mul_left _ p

def finalDepth (k : ℕ) := 2*k-2

def allOdd (k : ℕ) := solve k (finalDepth k)

theorem all_odd {k : ℕ} (lo : 3≤k) (odd : Odd k) (n : ℕ) :
    n∈allOdd k ↔ Extra n k := by
  rw [allOdd,solve_iff (by omega : 0<k),
    show finalDepth k+1=2*k-1 by unfold finalDepth;omega]
  exact and_iff_right_of_imp (band_bits n k lo odd)

theorem ordinary (n k : ℕ) : ways n k=∑ j ∈ Finset.range (k+1), n.choose j := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih => rw [increment,Window.Difference.to_choose,Finset.sum_range_succ,ih]

theorem ordinary_odd {k : ℕ} (lo : 3≤k) (odd : Odd k) (n : ℕ) :
    n∈allOdd k ↔ k<n ∧ ∃ b : ℕ, (∑ j ∈ Finset.range (k+1), n.choose j)=2^b := by
  rw [all_odd lo odd,power_iff,ordinary]

theorem cubic {k : ℕ} (lo : 3≤k) :
    (ledger k (finalDepth k)).length ≤ 2*k^3-k+1 := by
  apply (price (by omega : 0<k) _).trans
  have h : finalDepth k + 2=2*k := by unfold finalDepth;omega
  have e : (k+1)*(k*finalDepth k+1)+k=2*k^3+1 := by
    have t := congrArg (fun n => (k+1)*k*n) h
    nlinarith only [t]
  omega

theorem odd_contract {k : ℕ} (lo : 3≤k) (odd : Odd k) :
    (ledger k (finalDepth k)).Nodup ∧ (ledger k (finalDepth k)).length ≤ 2*k^3-k+1 ∧
    ∀ f : ℕ → Tag, (∀ n∈ledger k (finalDepth k), sample k n=f n) →
      ∀ n, n∈read k f (finalDepth k) ↔ Extra n k := by
  refine ⟨once (by omega : 0<k) _,cubic lo,?_⟩
  intro f same n
  rw [read_same (f:=sample k) (d:=finalDepth k) same]
  exact all_odd lo odd n

end Window.Narrow
