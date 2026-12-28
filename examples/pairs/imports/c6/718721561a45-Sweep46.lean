import ShortLanes
namespace Window.Drift
open Window.K Window.Warning Window.Samples Window.Settling Window.Derivative Window.Missing Finset

noncomputable def rows (d L : ℕ) := labelsAt 46 d L

-- t=0 is width d−1. Only the first coefficient moves with d.
def later (t : ℕ) :=
  8*2^(t-2) + 10*2^(t-3) + 11*2^(t-4) + 4*2^(t-5) + 4*2^(t-6)
def sweep (d t : ℕ) := mass d * 2^t + later t

theorem short {i : ℕ} (lo : i < 8) (t : ℕ) :
    rows (8+i) (7+i+t) = sweep (8+i) t := by
  have yes := List.all_eq_true.mp tested i (List.mem_range.mpr lo)
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
  obtain ⟨bound,h0,h1,h2,h3,h4,h5,prev⟩ := yes
  unfold rows labelsAt
  cases t with
  | zero =>
    rw [Nat.add_zero,projection (U:=8+i) (by omega),exact_lanes,prev]
    rw [sweep,pow_zero,mul_one]
    rfl
  | succ t =>
    have eq := totals (k:=46) (s:=3+i) (p:=5) (d:=8+i) (by decide) (by omega) 0 t
    rw [show 5+(3+i)=8+i by omega,exact_lanes] at eq
    rw [show 7+i+t.succ=8+i+t by omega,eq]
    have cap : ∀ r ∈ (lanes i).toFinset, waitFor i r < 6 :=
      fun r h => bound r (List.mem_toFinset.mp h)
    change ∑ r ∈ (lanes i).toFinset, 2^(t-waitFor i r) = _
    rw [by_wait (lanes i).toFinset (waitFor i) t cap]
    simp only [show 6=Nat.succ 5 by rfl, sum_range_succ, sum_range_zero]
    change 0 + bucket _ _ 0 * 2^(t-0) + bucket _ _ 1 * 2^(t-1) +
      bucket _ _ 2 * 2^(t-2) + bucket _ _ 3 * 2^(t-3) + bucket _ _ 4 * 2^(t-4) +
      bucket _ _ 5 * 2^(t-5) = _
    rw [h0,h1,h2,h3,h4,h5]
    simp only [sweep,later,Nat.pow_succ, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    ring

theorem twice (d t : ℕ) (lo : 6≤t) : sweep d (t+1) = 2*sweep d t := by
  unfold sweep later
  rw [show t+1-2=t-2+1 by omega,show t+1-3=t-3+1 by omega,show t+1-4=t-4+1 by omega,
      show t+1-5=t-5+1 by omega,show t+1-6=t-6+1 by omega]
  simp only [pow_succ]
  ring

theorem at16 (t : ℕ) : rows 16 (15+t)=sweep 16 t := by
  have first : ∀ u, u<7 → rows 16 (15+u)=sweep 16 u := by
    have h : (List.range 7).map (fun i => rows 16 (15+i)) =
        (List.range 7).map (sweep 16) :=
      congrArg (fun l : List ℕ => (l.drop 2).take 7) readings46
    exact fun u hu => List.map_inj_left.mp h u (List.mem_range.mpr hu)
  induction t with
  | zero => exact first _ (by decide)
  | succ t ih =>
    by_cases h : t < 6
    · exact first _ (by omega)
    · have h' := doubles (by decide : 0<46) (d:=16)
        (show Nat.log2 46+16 ≤ 15+t by rw [show Nat.log2 46=5 by decide]; omega)
        (fun _ le => surveyed46.ready.count (by decide) (by omega) 0)
      unfold rows at ih ⊢
      rw [←Nat.add_assoc,h',twice _ _ (by omega),ih]

theorem settled {d : ℕ} (lo : 12≤d) : mass d = 15 := by
  unfold mass
  split_ifs <;> omega

theorem all_widths {d : ℕ} (lo : 8≤d) (t : ℕ) :
    rows d (d-1+t) = sweep d t := by
  by_cases hd : d < 16
  · have h := short (show d-8 < 8 by omega) t
    rw [show 8+(d-8)=d by omega,show 7+(d-8)=d-1 by omega] at h
    exact h
  · have h := surveyed46.ready.shift (by decide : 16≤16)
      (show 5+8≤15+t by omega) (d-16)
    rw [show 16+(d-16)=d by omega,show 15+t+(d-16)=d-1+t by omega] at h
    calc
      _ = rows 16 (15+t) := h
      _ = sweep 16 t := at16 t
      _ = _ := by rw [sweep,sweep,settled (by omega : 12≤d),settled (by decide : 12≤16)]

theorem audited {i w W : ℕ} {f : ℕ → ℕ} (a : audit i W f = true)
    (limit : W≤9+i) (low : w<W) : rows (8+i) w = f w := by
  rw [rows,labelsAt,projection (U:=8+i) (by omega),exact_lanes]
  exact of_decide_eq_true (List.all_eq_true.mp a w (List.mem_range.mpr low))

-- Every equally offset width, however far out, is subject to exactly
-- the same exception. Right cancellation only needs 2^t to be positive.
theorem repeat_iff {d e : ℕ} (lo : 8≤d) (lt : d<e) (t : ℕ) :
    rows d (d-1+t) = rows e (e-1+t) ↔ 12≤d ∨ d=9 ∧ e=11 := by
  rw [all_widths lo,all_widths (by omega : 8≤e),sweep,sweep,Nat.add_right_cancel_iff,
    Nat.mul_left_inj (Nat.ne_of_gt (Nat.two_pow_pos _))]
  unfold mass
  split_ifs <;> omega

theorem tri (d : ℕ) (lo : 8≤d) :
    rows d (d-1) = mass d + 37 ∧ rows d d = 2*mass d + 37 ∧
    rows d (d+1) = 4*mass d + 37 := by
  have a := all_widths lo 0
  have b := all_widths lo 1
  have c := all_widths lo 2
  rw [show d-1+1=d by omega] at b
  rw [show d-1+2=d+1 by omega] at c
  rw [Nat.add_zero] at a
  rw [a,b,c]
  norm_num [sweep,later]
  omega

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

theorem below : (List.range 8).all (fun d => decide
    (2*sample 46 d (d-1)+sample 46 d (d+1)=3*sample 46 d d ↔
      1≤d ∧ d≤4)) = true := by decide +kernel

theorem quiet (d : ℕ) :
    2*rows d (d-1)+rows d (d+1)=3*rows d d ↔ (1≤d ∧ d≤4) ∨ 8≤d := by
  by_cases h : 8≤d
  · obtain ⟨a,b,c⟩ := tri d h
    omega
  · unfold rows labelsAt
    rw [←sample_eq,←sample_eq,←sample_eq,or_iff_left h]
    exact of_decide_eq_true (List.all_eq_true.mp below d (List.mem_range.mpr (by omega)))

def pulse (t : ℕ) :=
  if t=1 then 8 else if t=2 then 10 else if t=3 then 11 else
    if t=4 then 4 else if t=5 then 4 else 0

theorem histogram {d : ℕ} (lo : 8≤d) (t : ℕ) :
    2*rows d (d-1+t) + rows d (d-1+t+2) = 3*rows d (d-1+t+1) + pulse t := by
  rw [Nat.add_assoc,Nat.add_assoc,all_widths lo,all_widths lo,all_widths lo]
  by_cases le : 6≤t
  · rw [show t+2=t+1+1 by omega,twice _ _ (by omega),twice _ _ le,
        show pulse t=0 by unfold pulse; split_ifs <;> omega]
    omega
  · interval_cases t <;> norm_num [sweep,later,pulse] <;> omega

end Window.Drift

