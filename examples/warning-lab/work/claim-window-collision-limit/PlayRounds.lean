import PlaceTests

namespace DrawBatches
open TheSameDraw

theorem small_count (k len : Nat) :
    ((List.range len).filter (fun i => decide (i < k))).length=min k len := by
  induction len with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : n < k
    · simp [h];omega
    · simp [h];omega

theorem counted {a b c N p : Nat} (pos : 0<c) (pl : a≤p) (ph : p≤N)
    (size : p < a+(b+1)*c) :
    votes (probes N a c b) p=block a c p := by
  rw [votes,probes,List.filter_filter,List.filter_map,List.length_map]
  have each (i : Nat) :
      (pick p (a+(i+1)*c-1) && decide (a+(i+1)*c-1 < N)) = decide (i < block a c p) := by
    have z : 0 < (i+1)*c := Nat.mul_pos (Nat.succ_pos i) pos
    have t : i < block a c p ↔ (i+1)*c≤p-a := Nat.le_div_iff_mul_le pos
    apply Bool.eq_iff_iff.mpr
    simp only [pick,Bool.and_eq_true,decide_eq_true_eq,t]
    omega
  have eq := funext each
  rw [show ((fun d => pick p d && decide (d < N)) ∘ fun i => a+(i+1)*c-1) =
      (fun i => decide (i < block a c p)) from eq,small_count]
  have lt : block a c p < b+1 :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  omega

/-- A concrete implementation. The only access to the hidden threshold
    is through answers to valid draws in the prescribed batches. -/
def play (N : Nat) (ask : Nat → Bool) : Nat → List Nat → Nat
  | a,[] => a
  | a,b::bs =>
    let c := capacity bs
    let ds := probes N a c b
    let yes := (ds.filter ask).length
    play N ask (a+yes*c) bs

theorem play_interval (bs : List Nat) {a p N : Nat} (lo : a≤p)
    (hi : p≤N) (cap : p < a+capacity bs) : play N (pick p) a bs=p := by
  induction bs generalizing a with
  | nil =>
    rw [capacity] at cap
    rw [play]
    omega
  | cons b bs ih =>
    let c := capacity bs
    change play N (pick p) (a+votes (probes N a c b) p*c) bs=p
    rw [counted (positive bs) lo hi cap]
    have e := inside (positive bs) lo
    rw [Nat.succ_mul] at e
    unfold c
    apply ih e.1
    omega

theorem recovers {N p : Nat} (h : p≤N) (bs : List Nat) (fits : N+1≤capacity bs) :
    play N (pick p) 0 bs=p :=
  play_interval bs (Nat.zero_le p) h (by omega)

theorem bits (d : Nat) : capacity (List.replicate d 1)=2^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [List.replicate_succ,capacity,ih,Nat.pow_succ,Nat.mul_comm]

theorem binary (N d : Nat) : Universal N (List.replicate d 1) ↔ N+1≤2^d := by
  rw [capacity_iff,bits]

theorem rounds (N a b : Nat) : Universal N [a,b] ↔ N+1≤(a+1)*(b+1) := by
  rw [capacity_iff,capacity,capacity,capacity,Nat.mul_one]

end DrawBatches
