import Tubes

noncomputable section
namespace Cross
open Leaky Power Tubes

def locked : ℕ := 999410000000
def splitRate : ℕ := 999409250000
def small : Box := ⟨0,667000000⟩
def point : Box := ⟨0,0⟩
def returns (x y : Box) : Bool := decide (x.u ≤ small.u) && decide (y.u ≤ small.u)
def parts (x y : Box) : Bool := below (raw splitRate A x) && above (raw splitRate B y)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem lock_certificate : certify locked returns 249 small small = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem split_certificate : certify splitRate parts 248 point point = true := by
  decide +kernel

theorem valid_locked : valid (rate locked) := by norm_num [valid,rate,locked,S]
theorem valid_split : valid (rate splitRate) := by norm_num [valid,rate,splitRate,S]

theorem returned {x y : Box} {j : ℕ} (h : returns x y = true)
    (inb : atTime locked x y j) : atTime locked small small j := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
  have l : (x.u:ℝ) ≤ small.u := by exact_mod_cast of_decide_eq_true u
  have r : (y.u:ℝ) ≤ small.u := by exact_mod_cast of_decide_eq_true v
  have keep (z : ℝ) (i : Box) (d : holds i z) (e : (i.u:ℝ) ≤ small.u) :
      holds small z := by
    exact ⟨le_trans (show (small.l:ℝ) ≤ i.l by simp [small]) d.1,d.2.trans e⟩
  exact ⟨keep _ _ inb.1 l,keep _ _ inb.2 r⟩

theorem repeated (m : ℕ) :
    Matched (rate locked) (249*m) ∧ atTime locked small small (249*m) := by
  induction m with
  | zero => simp [Matched,atTime,holds,bal,small]
  | succ m ih =>
    obtain ⟨agree,x,y,f,e⟩ := sound lock_certificate ih.2
    rw [Nat.mul_succ]
    refine ⟨?_,returned f e⟩
    intro i l
    by_cases h : i<249*m
    · exact ih.1 i h
    · exact agree i (le_of_not_gt h) l

/-- At 590 parts per million there is no funded read, for any finite
    number of externally supplied pulses. -/
theorem never_590ppm : ¬ Ever (rate locked) (rate locked) := by
  rintro ⟨n,yes⟩
  have same : Matched (rate locked) (n+1) :=
    fun j hj => (repeated (n+1)).1 j (by omega)
  have v : rate locked ≤ 0.99941 := by norm_num [rate,locked,S]
  exact blocked valid_locked valid_locked v v n same yes

theorem diverge :
    Matched (rate splitRate) 248 ∧
    extra (rate splitRate) a 248 ≠ extra (rate splitRate) b 248 := by
  have init : atTime splitRate point point 0 := by simp [atTime,holds,bal,point]
  obtain ⟨agree,x,y,h,f⟩ := sound split_certificate init
  refine ⟨fun i hi => agree i (Nat.zero_le i) hi,?_⟩
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  have u := (no_bonus (raw_ok price_a f.1) l).1
  have v := (yes_bonus (raw_ok price_b f.2) r).1
  have k : extra (rate splitRate) a 248 = 0 := u
  have j : extra (rate splitRate) b 248 = 1 := v
  exact fun t => zero_ne_one (k.symm.trans (t.trans j))

/-- At 590.75 parts per million the first possible reading is pulse 249. -/
theorem first_590_75ppm :
    Poor (rate splitRate) (rate splitRate) 248 ∧
    Ready (rate splitRate) (rate splitRate) 248 := by
  have v : rate splitRate ≤ 0.99941 := by norm_num [rate,splitRate,S]
  have p : 0.4 ≤ rate splitRate := by norm_num [rate,splitRate,S]
  have past : Poor (rate splitRate) (rate splitRate) 248 := by
    intro j hj
    exact blocked valid_split valid_split v v j
      (fun i hi => diverge.1 i (by omega))
  obtain ⟨n,hn,h⟩ := mismatch valid_split p 248 diverge.2
  have e : n=248 := le_antisymm hn (le_of_not_gt fun h' => past n h' h)
  exact ⟨past,e ▸ h⟩

theorem more_loss_can_help :
    rate splitRate < rate locked ∧ ¬ Ever (rate locked) (rate locked) ∧
    Ever (rate splitRate) (rate splitRate) :=
  ⟨by norm_num [rate,splitRate,locked,S],never_590ppm,248,first_590_75ppm.2⟩

end Cross
