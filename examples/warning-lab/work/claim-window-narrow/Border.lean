import InBounds
namespace Window.Narrow
open Window.K Window.Warning

-- The shorter run uses exactly the old addresses inside the chosen
-- interval, even if the original search continues for many more levels.
theorem later_ledger {k : ℕ} (hk : 0<k) (d t n : ℕ) (low : n<2^d*(k+1)) :
    n∈ledger k (d+t) ↔ n∈ledger k d := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←Nat.add_assoc,ledger,request,List.mem_append,here_full,batch_rows]
    have stop : ¬n ∈ (active k (d+t)).flatMap (added k (d+t)) := by
      intro h
      obtain ⟨r,m,a⟩ := List.mem_flatMap.mp h
      have small := Nat.mul_le_mul_right (k+1)
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : d≤d+t))
      exact low.not_ge (small.trans (within (active_lt hk m) a).1)
    exact (or_iff_left stop).trans ih

theorem clipped {k N : ℕ} (hk : 0<k) (fits : k+1≤N) (short : N≤2*(k+1))
    (d t n : ℕ) :
    n∈closedLedger k d N ↔ n∈ledger k (d+1+t) ∧ n<2^d*N := by
  have cap := Nat.mul_le_mul_left (2^d) short
  rw [←Nat.mul_assoc,←pow_succ] at cap
  constructor
  · intro mem
    have low := bounded hk fits d n mem
    exact ⟨(later_ledger hk (d+1) t n (low.trans_le cap)).mpr ((subset_next short d).subset mem),low⟩
  · rintro ⟨mem,low⟩
    have h := (later_ledger hk (d+1) t n (low.trans_le cap)).mp mem
    rw [ledger,request,here_full,batch_rows,List.mem_append] at h
    rcases h with first|last
    · exact List.mem_append_left _ first
    obtain ⟨r,m,a⟩ := List.mem_flatMap.mp last
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨r,m,(is_fresh _ _ _ _ _).mpr ⟨_,Nat.le_add_right (k+1) i,?_,rfl⟩⟩
    exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left _ _).trans_lt low)

def expense (k d N : ℕ) :=
  (k+1)*(2^k.log2+k*(d-k.log2)) + (N-(k+1))*k

theorem budget {k : ℕ} (hk : 0<k) {d : ℕ} (le : k.log2≤d) (N : ℕ) :
    (closedLedger k d N).length ≤ expense k d N := by
  rw [closedLedger,List.length_append,extra_size,expense]
  exact Nat.add_le_add (refined hk d le)
    (Nat.mul_le_mul_left _ ((narrow hk d).trans (min_le_left _ _)))

end Window.Narrow
