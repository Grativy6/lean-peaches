import Stopping
namespace Window.Narrow
open Window.K Window.Warning

-- The cut can start after any h shallow levels. Placing it one
-- step past floor(log₂ k) avoids charging 17 classes to a 16-slot layer.
def cap (k h d : ℕ) := (k+1)*(2^h+k*(d-h))

theorem any_cut {k h d : ℕ} (hk : 0<k) (le : h≤d) :
    (ledger k d).length ≤ cap k h d := by
  have p : work k d + 1 ≤ 2^h+k*(d-h) := by
    induction d,le using Nat.le_induction with
    | base => simpa using work_range hk h
    | succ d lo ih =>
      have bound := (narrow hk d).trans (min_le_left _ _)
      rw [work,show d+1-h=d-h+1 by omega,Nat.mul_succ]
      omega
  rw [exact_queries]
  exact Nat.mul_le_mul_left _ p

theorem bill {k h d : ℕ} (hk : 0<k) (le : h≤d) (N : ℕ) :
    (closedLedger k d N).length ≤ cap k h d + (N-(k+1))*k := by
  rw [closedLedger,List.length_append,extra_size]
  exact Nat.add_le_add (any_cut hk le)
    (Nat.mul_le_mul_left _ ((narrow hk d).trans (min_le_left _ _)))

def replyBits (k d N : ℕ) :=
  tagBits k d*(ledger k d).length+(extras k d N).length

theorem charge {k h d : ℕ} (hk : 0<k) (le : h≤d) (N : ℕ) :
    replyBits k d N ≤ tagBits k d * cap k h d + (N-(k+1))*k := by
  rw [replyBits,extra_size]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (any_cut hk le))
    (Nat.mul_le_mul_left _ ((narrow hk d).trans (min_le_left _ _)))

theorem remote_finish {k : ℕ} (hk : 0<k) (d N : ℕ) :
    sealedRead k d N (remote k d) (bell k)=inside k d N :=
  closed_replay (received hk d) fun _ _ => rfl

theorem no_tail (m d : ℕ) :
    extras (2^m-1) d (2^m)=[] := by
  apply List.eq_nil_of_length_eq_zero
  rw [extra_size]
  have := Nat.two_pow_pos m
  rw [show 2^m-(2^m-1+1)=0 by omega,zero_mul]

theorem exact_dyadic_cost (m e : ℕ) :
    (closedLedger (2^m) (m+e) (2^(m+1))).length=
    (2^m+1)*(2^m+2^m*e)+(2^m-1)*2^m := by
  rw [closedLedger,List.length_append,price_attained,extra_size,tight,
    min_eq_left (Nat.pow_le_pow_right (by decide) (by omega : m≤m+e)),pow_succ]
  rw [show 2^m*2-(2^m+1)=2^m-1 by omega]

theorem in_range_seventeen :
    (ledger 17 32).length ≤ 8838 ∧ (ledger 17 28).length ≤ 7614 ∧
    (book 17).length ≤ 7852 ∧ replyBits 17 28 32 ≤ 83992 ∧
    (book 17).Nodup ∧ (∀ n∈book 17, n<2^33) ∧
    (∀ n, n∈sealedRead 17 28 32 (remote 17 28) (bell 17) ↔ Extra n 17) := by
  have hk : 0<17 := by decide
  have le : 5≤28 := by decide
  refine ⟨(any_cut hk (by decide : 5≤32)).trans (by decide),
    (any_cut hk le).trans (by decide),
    (bill hk le 32).trans (by decide),(charge hk le 32).trans (by decide),
    (inside_price (by decide : 3≤17)).1,fun n a => ((book_iff (by decide : 3≤17) n).mp a).2,?_⟩
  rw [remote_finish hk]
  exact stop_seventeen.2.2.2.2.2

end Window.Narrow
