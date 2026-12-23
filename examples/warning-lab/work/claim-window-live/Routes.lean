import Early
namespace Window.Live
open Window.Warning Window.Warning.Lift Window.K

-- Fixed depth is convenient for counting. After deciding we may pad
-- a shorter path with ignored queries at the same index.
def pad (t : ℕ) : (d : ℕ) → Plan d
  | 0 => .leaf
  | d+1 => .ask t (pad t d) (pad t d)

def scan : (xs : List ℕ) → Plan (xs.length+1)
  | [] => .ask 15 .leaf .leaf
  | t::ts => .ask t (pad (t+1) (ts.length+1)) (scan ts)

def eight : Plan 8 := scan [0,3,5,7,9,11,13]
def five (c : Fin 2) : Plan 5 :=
  if c=0 then scan [0,10,12,14] else scan [2,4,6,8]

def side (i : ℕ) : Fin 2 := if i<8 then 0 else 1
def opposite (c : Fin 2) : Fin 2 := if c=0 then 1 else 0

theorem changed (c : Fin 2) : opposite c ≠ c := by unfold opposite;split <;> omega

set_option maxHeartbeats 2500000 in
theorem eight_table :
    ∀ i j : Fin 15, i≠j → walk eight (data14 i.val) ≠ walk eight (data14 j.val) := by
  decide +kernel

theorem eight_distinguish : Distinguishes (record (k:=14) eight) 14 := by
  intro x xl xh y yl yh e
  by_contra bad
  have ne := eight_table ⟨x-15,by omega⟩ ⟨y-15,by omega⟩ (by
    intro eq
    have u : x-15=y-15 := congrArg Fin.val eq
    omega)
  have back (i : ℕ) (lo : 15 ≤ i) : data14 (i-15) = Trace 14 1 i := by
    funext t
    rw [data_exact,Nat.add_sub_of_le lo]
  change walk eight (data14 (x-15)) ≠ walk eight (data14 (y-15)) at ne
  rw [back _ xl,back _ yl] at ne
  exact ne e

theorem eight_iff : Predict (record (k:=14) eight) 14 15 2 ↔ Only 14 :=
  (serial (by decide : 0<14) eight).trans (and_iff_left eight_distinguish)

def clock (n : ℕ) := (n-15)%16

def ticket (n : ℕ) :=
  let c := side (clock n)
  if n≤29 then c else opposite c

-- A row assigned to a tree is distinguished from all other phases.
set_option maxHeartbeats 2500000 in
theorem five_table :
    ∀ i j : Fin 16, i≠j →
      walk (five (side i.val)) (data14 i.val) ≠ walk (five (side i.val)) (data14 j.val) := by
  decide +kernel

theorem clock_exact (n : ℕ) (lo : 15≤n) : Trace 14 1 n = data14 (clock n) := by
  have e : Trace 14 1 n = Trace 14 1 (15+clock n) := by
    apply (parity_phase (by decide : 0<14) _ _).mpr
    change n%16=(15+(n-15)%16)%16
    rw [Nat.add_mod_mod,Nat.add_sub_of_le lo]
  rw [e]
  exact funext fun i => (data_exact _ i).symm

theorem five_unique {x y : ℕ} (xl : 15≤x) (yl : 15≤y) (live : x≤29)
    (same : ticket x=ticket y)
    (e : record (k:=14) (five (ticket x)) x=record (k:=14) (five (ticket x)) y) : x=y := by
  have q : ticket x=side (clock x) := ite_eq_left live
  rw [record,record,q,clock_exact x xl,clock_exact y yl] at e
  have ce : clock x=clock y := by
    by_contra ne
    exact five_table ⟨clock x,Nat.mod_lt _ (by decide : 0<16)⟩
      ⟨clock y,Nat.mod_lt _ (by decide : 0<16)⟩
      (fun eq => ne (congrArg Fin.val eq)) e
  have h : y≤29 := by
    by_contra far
    have v : ticket y=opposite (side (clock y)) := ite_eq_right far
    rw [q,v,ce] at same
    exact changed _ same.symm
  unfold clock at ce
  omega

theorem five_suffices (only : Only 14) : Early 5 := by
  apply (early_iff 5).mpr
  refine ⟨ticket,five,?_⟩
  intro c x y xl yl a b e
  by_cases live : x≤29
  · rw [←a] at e
    rw [five_unique xl yl live (a.trans b.symm) e]
    exact fun _ => Iff.rfl
  by_cases also : y≤29
  · rw [←b] at e
    rw [five_unique yl xl also (b.trans a.symm) e.symm]
    exact fun _ => Iff.rfl
  intro t
  exact iff_of_false (fun hit => by have := only _ hit;omega)
    (fun hit => by have := only _ hit;omega)

end Window.Live
