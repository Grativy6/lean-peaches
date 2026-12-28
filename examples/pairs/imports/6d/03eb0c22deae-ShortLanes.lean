import LaneTotals
namespace Window.Drift
open Window.K Window.Warning Window.Samples Window.Settling Window.Derivative Window.Missing Finset

-- Grow the small sieve one digit at a time. A discarded prefix can
-- never return at a greater depth with a stronger count requirement.
def lanes : ℕ → List ℕ
  | 0 => Window.Missing.first 46 5 3 8
  | i+1 => narrow 46 5 (3+i+1) (8+i+1) (3+i) 1 (lanes i)

theorem exact_lanes (i N : ℕ) :
    support 46 (8+i) (8+i) N = (lanes i).toFinset := by
  induction i with
  | zero => exact exact_sieve (p:=5) (s:=3) (by decide) (by decide) N
  | succ i ih =>
    have hi : 46 < 2*2^5 := by decide
    have pay : 8+i+1 ≤ 2*(3+i+1)+2 := by omega
    ext r
    constructor
    · intro h
      obtain ⟨n,u,hit,rfl⟩ := support_iff.mp h
      have old : n%stride 5 (3+i) ∈ lanes i := by
        rw [←List.mem_toFinset,←ih]
        exact support_iff.mpr ⟨n,u,dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) hit,
          by unfold stride;rw [←Nat.add_assoc]⟩
      rw [lanes,List.mem_toFinset,show 8+i.succ=5+(3+i+1) by omega]
      exact still_listed rfl hi pay old hit
    · intro h
      rw [lanes,List.mem_toFinset,narrow] at h
      obtain ⟨hr,ok⟩ := List.mem_filter.mp h
      obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
      have hj' : j < 2 := List.mem_range.mp hj
      have lo := small (ih.symm ▸ List.mem_toFinset.mpr hb :
        b ∈ support 46 (8+i) (8+i) N)
      rw [show support 46 (8+i.succ) (8+i.succ) N = support 46 (5+(3+i+1)) (8+i+1) N by
        rw [show 5+(3+i+1)=8+i.succ by omega]; rfl]
      rw [exact_sieve hi pay,List.mem_toFinset,Window.Missing.first]
      refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_,ok⟩
      unfold stride
      rw [show 5+(3+i)=8+i by omega,show 5+(3+i+1)=8+i+1 by omega,pow_succ]
      interval_cases j <;> simp <;> omega

def waitFor (i : ℕ) := frozen 46 5 (3+i) (8+i)
def mass (d : ℕ) := if d=8 then 8 else if d=9 then 11 else if d=10 then 13
  else if d=11 then 11 else 15

def certify (i : ℕ) : Bool :=
  let xs := lanes i
  let c := bucket xs.toFinset (waitFor i)
  let a := mass (8+i)
  xs.all (fun r => decide (waitFor i r < 6)) &&
   decide (c 0 = 2*a ∧ c 1 = 8 ∧ c 2 = 10 ∧ c 3 = 11 ∧ c 4 = 4 ∧ c 5 = 4 ∧
     (xs.toFinset.image (fun n => n%2^(7+i))).card = a+37)

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000

theorem tested : (List.range 8).all certify = true := by decide +kernel

-- Keep the full early columns to allow comparison at *different* widths.
def early9 (w : ℕ) := if w≤5 then 2^w else if w=6 then 42 else 44
def early11 (w : ℕ) := if w≤5 then 2^w else if w=6 then 41 else if w≤8 then 43 else 44

def audit (i W : ℕ) (target : ℕ → ℕ) :=
  (List.range W).all (fun w =>
    decide (((lanes i).toFinset.image (fun n => n%2^w)).card = target w))

theorem early : audit 1 8 early9 = true ∧ audit 3 10 early11 = true := by decide +kernel

end Window.Drift

