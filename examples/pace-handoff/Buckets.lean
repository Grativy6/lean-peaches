import LockedPasts

/- Fill slots from the front. At level l a continuing history
   has a supply limit 2^(l-k) after the frozen level k.
   The final two possible hold positions are kept at one apiece. -/
namespace Buckets
open Finset
variable {l k i a : ℕ}

def fill (a q i : ℕ) := (a-i*q)-(a-(i+1)*q)

theorem as_min (a q i) : fill a q i=min q (a-i*q) := by
  rw [fill,Nat.succ_mul]
  omega

theorem telescope (a q m : ℕ) :
    (∑ i ∈ range m, fill a q i) + (a-m*q)=a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,fill,Nat.succ_mul]
    omega

theorem enough (a q m : ℕ) (p : 0<q) (h : a≤m) :
    (∑ i ∈ range m, fill a q i)=a := by
  have g := telescope a q m
  have l := h.trans (Nat.le_mul_of_pos_right m p)
  omega

def cap (k l : ℕ) := 2^(l-k)
def amount (k l i : ℕ) :=
  if i+3≤l then fill (l-2) (cap k l) i else 1

theorem pos (k l) : 0<cap k l := by unfold cap; positivity

theorem before (h : l≤k) (i : ℕ) : amount k l i=1 := by
  have e : cap k l=1 := by simp [cap,Nat.sub_eq_zero_of_le h]
  rw [amount]
  split
  · rw [as_min,e,mul_one]
    omega
  rfl

theorem full (k l : ℕ) :
    (∑ i ∈ range (l-2), amount k l i)=l-2 := by
  refine (sum_congr rfl ?_).trans (enough _ _ _ (pos k l) le_rfl)
  intro i v
  rw [mem_range] at v
  rw [amount,ite_eq_left (by omega)]

theorem old (k l : ℕ) :
    (∑ i ∈ range (l-1), amount k l i)=l-1 := by
  by_cases g : 2≤l
  · have eq : l-1=(l-2)+1 := by omega
    rw [eq,sum_range_succ,full,amount,ite_eq_right (by omega)]
  rw [show l-1=0 by omega,sum_range_zero]

theorem new (k l : ℕ) :
    (∑ i ∈ range (l-1), amount k (l+1) i)=l-1 := by
  simpa using full k (l+1)

theorem legal (h : k≤l) (i : ℕ) :
    amount k (l+1) i ≤ 2*amount k l i := by
  have u := pos k (l+1)
  have w : cap k (l+1)=cap k l*2 := by
    rw [cap,cap,show l+1-k=l-k+1 by omega,pow_succ]
  rw [amount,amount]
  split_ifs
  · rw [as_min,as_min,w,← Nat.mul_assoc]
    omega
  · rw [as_min]
    have := Nat.le_mul_of_pos_right i u
    omega
  · omega
  · decide

theorem lit (h : i+3≤l) :
    0<amount k l i ↔ i*cap k l<l-2 := by
  have p := pos k l
  rw [amount,ite_eq_left h,as_min]
  omega

end Buckets
