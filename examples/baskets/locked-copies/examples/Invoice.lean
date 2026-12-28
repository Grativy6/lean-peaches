import SlotRepair
open RunNames LineItems EveryQuote DecisionTime SlotRepair
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def allTests : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | x+1, p => allTests x p && p x
private theorem allTests_iff (n : Nat) (p : Nat → Bool) :
    allTests n p = true ↔ ∀ i,i<n → p i=true := by
  induction n with
  | zero => simp [allTests]
  | succ n ih =>
    rw [allTests,Bool.and_eq_true,ih]
    exact ⟨fun ⟨h,l⟩ i hi => by
      by_cases e : i=n
      · exact e.symm ▸ l
      · exact h i (by omega),
      fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩⟩

def equalBits (n : Nat) (s t : Mark) := allTests n (fun i => s i == t i)

private theorem bits {n s t} (h : equalBits n s t=true) : ∀ i,i<n → s i=t i :=
  fun i l => eq_of_beq ((allTests_iff _ _).mp h i l)

def RecordClaim (k n : Nat) (w : View) (l : Mark) (p a code free gaps b m : Nat)
    (blocked : Bool) (bad absent veto : Mark) :=
  (∀ i,i<n → bad i=Wrong w i) ∧
  (∀ x,x<k → absent x=Skip n w AllSlots x) ∧
  (∀ i,i<n → veto i=(l i && Wrong w i)) ∧
  Free n l=free ∧ Gaps k n w l=gaps ∧ Bad n w=b ∧ Missing k n w=m ∧
  Blocked n w l=blocked ∧ Score k n w l p a=code ∧
  (Allows k n w l p a ↔ code=0) ∧
  (∀i j,Allows k n w l i j ↔ blocked=false ∧ gaps≤free+j ∧ b≤i ∧ m≤i+j)

theorem diagnose (k n : Nat) (w : View) (l : Mark) (p a code free gaps b m : Nat)
    (blocked : Bool) (bad absent veto : Mark)
    (d : equalBits n bad (Wrong w)=true)
    (e : equalBits k absent (Skip n w AllSlots)=true)
    (f : equalBits n veto (fun i => l i && Wrong w i)=true)
    (r : Free n l=free) (s : Gaps k n w l=gaps)
    (g : Bad n w=b) (z : Missing k n w=m)
    (h : Blocked n w l=blocked) (c : Score k n w l p a=code) :
    RecordClaim k n w l p a code free gaps b m blocked bad absent veto := by
  refine ⟨bits d,bits e,bits f,r,s,g,z,h,c,?_,?_⟩
  · rw [← c];exact (score_law _ _ _ _ _ _).symm
  · intro i j
    rw [← h,← r,← s,← g,← z]
    have pass : Blocked n w l=false ↔ Safe n w l := block_law _ _ _
    rw [pass]
    exact budget_law _ _ _ _ _ _

def Price (k n : Nat) (w : View) (l : Mark) (b floor top total : Nat) :=
  (∀c,WholePrice k n w l c ↔ total≤c) ∧
  (∀i j,Best k n w l i j ↔ floor≤j ∧ j≤top ∧ total=i+j) ∧
  Bad n w=b ∧ MinAdd k n w l=floor ∧ top=total-b ∧ MinTouch k n w=total

theorem price (k n : Nat) (w : View) (l : Mark) (b floor top total : Nat)
    (safe : Blocked n w l=false) (x : Bad n w=b) (y : MinAdd k n w l=floor)
    (z : top=total-b) (t : MinTouch k n w=total) :
    Price k n w l b floor top total := by
  have p := (block_law n w l).mp safe
  refine ⟨?_,?_,x,y,z,t⟩
  · intro c;rw [← t]
    exact Iff.trans (total_law _ _ _ _ _) (and_iff_right p)
  · intro i j
    apply Iff.trans (segment_law _ _ _ _ _ _)
    have low : b≤total := by rw [← x,← t];exact Nat.le_max_left _ _
    simp only [both,leN,eqN,addN,p,and_iff_right,t,x,y]
    omega

theorem impossible (k n : Nat) (w : View) (l : Mark) (h : Blocked n w l=true) :
    ∀i j, ¬Allows k n w l i j :=
  fun _ _ v => Bool.noConfusion (h.symm.trans ((block_law n w l).mpr (necessary_law _ _ _ _ _ _ v).1))

def Plan (k n : Nat) (w : View) (l : Mark) (p a old added : Nat) (v : View) :=
  Extension k n w l added v ∧ size n (Changed w v)=old ∧ old≤p ∧ added≤a ∧
  Best k n w l old added ∧ (∀i j, Allows k n w l i j → j≤a → old≤i)

theorem verifyPlan (k n : Nat) (w : View) (l : Mark) (p a old added : Nat) (v : View)
    (pin : allTests n (fun i => !l i || sameN (w i) (v i))=true)
    (good : Blocked (n+added) v AllSlots=false)
    (all : allTests k (fun x => !Skip (n+added) v AllSlots x)=true)
    (cost : size n (Changed w v)=old)
    (fit : below p old=false) (room : below a added=false)
    (sum : old+added=MinTouch k n w) (least : MinOld k n w a=old) :
    Plan k n w l p a old added v := by
  have done : Extension k n w l added v := by
    refine ⟨?_,(block_law _ _ _).mp good,?_⟩
    · intro i g x
      have y := (allTests_iff _ _).mp pin i g
      change l i=true at x
      rw [x] at y
      exact show w i=v i from of_decide_eq_true y
    · intro x g
      have y : Skip (n+added) v AllSlots x=false := by
        simpa using (allTests_iff _ _).mp all _ g
      obtain ⟨i,z,_,r⟩ := (missing_law _ _ _ _).mp y
      exact ⟨i,z,r⟩
  have ok : Allows k n w l old added := ⟨added,Nat.le_refl _,v,done,Nat.le_of_eq cost⟩
  obtain ⟨s,c,b,_⟩ := (frontier_law _ _ _ _ _ _).mp ok
  refine ⟨done,cost,Nat.le_of_not_lt (of_decide_eq_false fit),
    Nat.le_of_not_lt (of_decide_eq_false room),(segment_law _ _ _ _ _ _).mpr ⟨s,c,b,sum⟩,?_⟩
  intro i j h le
  have r := ((old_law _ _ _ _ _ _).mp h).2.2
  unfold leN MinOld larger minus at r
  unfold MinOld larger minus at least
  omega

def raw0 (i : Nat) : Nat := [1, 1, 2, 0][i]?.getD 0
def frozen0 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
def bad0 (i : Nat) : Bool := [false, false, false, true][i]?.getD false
def missing0 (i : Nat) : Bool := [false, false, true, true][i]?.getD false
def locked0 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
theorem sheet_0 : RecordClaim 4 4 raw0 frozen0 2 0 0 3 3 1 2 false bad0 missing0 locked0 := by
  exact diagnose 4 4 raw0 frozen0 2 0 0 3 3 1 2 false bad0 missing0 locked0 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_0 : Price 4 4 raw0 frozen0 1 0 1 2 := by
  exact price 4 4 raw0 frozen0 1 0 1 2 rfl rfl rfl rfl rfl
def target0 (i : Nat) : Nat := [1, 4, 2, 3][i]?.getD 0
theorem plan_0 : Plan 4 4 raw0 frozen0 2 0 2 0 target0 := by
  exact verifyPlan 4 4 raw0 frozen0 2 0 2 0 target0 rfl rfl rfl rfl rfl rfl rfl rfl

def raw1 (i : Nat) : Nat := [1, 1, 2, 0][i]?.getD 0
def frozen1 (i : Nat) : Bool := [true, true, false, false][i]?.getD false
def bad1 (i : Nat) : Bool := [false, false, false, true][i]?.getD false
def missing1 (i : Nat) : Bool := [false, false, true, true][i]?.getD false
def locked1 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
theorem sheet_1 : RecordClaim 4 4 raw1 frozen1 1 1 0 2 3 1 2 false bad1 missing1 locked1 := by
  exact diagnose 4 4 raw1 frozen1 1 1 0 2 3 1 2 false bad1 missing1 locked1 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_1 : Price 4 4 raw1 frozen1 1 1 1 2 := by
  exact price 4 4 raw1 frozen1 1 1 1 2 rfl rfl rfl rfl rfl
def target1 (i : Nat) : Nat := [1, 1, 2, 3, 4][i]?.getD 0
theorem plan_1 : Plan 4 4 raw1 frozen1 1 1 1 1 target1 := by
  exact verifyPlan 4 4 raw1 frozen1 1 1 1 1 target1 rfl rfl rfl rfl rfl rfl rfl rfl

def raw2 (i : Nat) : Nat := [1, 1, 2, 0][i]?.getD 0
def frozen2 (i : Nat) : Bool := [false, false, false, true][i]?.getD false
def bad2 (i : Nat) : Bool := [false, false, false, true][i]?.getD false
def missing2 (i : Nat) : Bool := [false, false, true, true][i]?.getD false
def locked2 (i : Nat) : Bool := [false, false, false, true][i]?.getD false
theorem sheet_2 : RecordClaim 4 4 raw2 frozen2 1 1 1 3 4 1 2 true bad2 missing2 locked2 := by
  exact diagnose 4 4 raw2 frozen2 1 1 1 3 4 1 2 true bad2 missing2 locked2 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_2 : ∀i j, ¬Allows 4 4 raw2 frozen2 i j := by
  exact impossible 4 4 raw2 frozen2 rfl

def raw3 (i : Nat) : Nat := [1, 1, 2, 0][i]?.getD 0
def frozen3 (i : Nat) : Bool := [true, true, false, false][i]?.getD false
def bad3 (i : Nat) : Bool := [false, false, false, true][i]?.getD false
def missing3 (i : Nat) : Bool := [false, false, true, true][i]?.getD false
def locked3 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
theorem sheet_3 : RecordClaim 4 4 raw3 frozen3 2 0 2 2 3 1 2 false bad3 missing3 locked3 := by
  exact diagnose 4 4 raw3 frozen3 2 0 2 2 3 1 2 false bad3 missing3 locked3 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_3 : Price 4 4 raw3 frozen3 1 1 1 2 := by
  exact price 4 4 raw3 frozen3 1 1 1 2 rfl rfl rfl rfl rfl

def raw4 (i : Nat) : Nat := [1, 1, 2, 0][i]?.getD 0
def frozen4 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
def bad4 (i : Nat) : Bool := [false, false, false, true][i]?.getD false
def missing4 (i : Nat) : Bool := [false, false, true, true][i]?.getD false
def locked4 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
theorem sheet_4 : RecordClaim 4 4 raw4 frozen4 0 2 4 4 4 1 2 false bad4 missing4 locked4 := by
  exact diagnose 4 4 raw4 frozen4 0 2 4 4 4 1 2 false bad4 missing4 locked4 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_4 : Price 4 4 raw4 frozen4 1 0 1 2 := by
  exact price 4 4 raw4 frozen4 1 0 1 2 rfl rfl rfl rfl rfl

def raw5 (i : Nat) : Nat := [1, 1, 2, 0][i]?.getD 0
def frozen5 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
def bad5 (i : Nat) : Bool := [false, false, false, true][i]?.getD false
def missing5 (i : Nat) : Bool := [false, false, true, true][i]?.getD false
def locked5 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
theorem sheet_5 : RecordClaim 4 4 raw5 frozen5 1 0 8 4 4 1 2 false bad5 missing5 locked5 := by
  exact diagnose 4 4 raw5 frozen5 1 0 8 4 4 1 2 false bad5 missing5 locked5 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_5 : Price 4 4 raw5 frozen5 1 0 1 2 := by
  exact price 4 4 raw5 frozen5 1 0 1 2 rfl rfl rfl rfl rfl

def raw6 (i : Nat) : Nat := [1, 1, 2, 0][i]?.getD 0
def frozen6 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
def bad6 (i : Nat) : Bool := [false, false, false, true][i]?.getD false
def missing6 (i : Nat) : Bool := [false, false, true, true][i]?.getD false
def locked6 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
theorem sheet_6 : RecordClaim 4 4 raw6 frozen6 2 1 0 4 4 1 2 false bad6 missing6 locked6 := by
  exact diagnose 4 4 raw6 frozen6 2 1 0 4 4 1 2 false bad6 missing6 locked6 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_6 : Price 4 4 raw6 frozen6 1 0 1 2 := by
  exact price 4 4 raw6 frozen6 1 0 1 2 rfl rfl rfl rfl rfl
def target6 (i : Nat) : Nat := [1, 1, 2, 3, 4][i]?.getD 0
theorem plan_6 : Plan 4 4 raw6 frozen6 2 1 1 1 target6 := by
  exact verifyPlan 4 4 raw6 frozen6 2 1 1 1 target6 rfl rfl rfl rfl rfl rfl rfl rfl

def raw7 (i : Nat) : Nat := [][i]?.getD 0
def frozen7 (i : Nat) : Bool := [][i]?.getD false
def bad7 (i : Nat) : Bool := [][i]?.getD false
def missing7 (i : Nat) : Bool := [][i]?.getD false
def locked7 (i : Nat) : Bool := [][i]?.getD false
theorem sheet_7 : RecordClaim 0 0 raw7 frozen7 0 0 0 0 0 0 0 false bad7 missing7 locked7 := by
  exact diagnose 0 0 raw7 frozen7 0 0 0 0 0 0 0 false bad7 missing7 locked7 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_7 : Price 0 0 raw7 frozen7 0 0 0 0 := by
  exact price 0 0 raw7 frozen7 0 0 0 0 rfl rfl rfl rfl rfl
def target7 (i : Nat) : Nat := [][i]?.getD 0
theorem plan_7 : Plan 0 0 raw7 frozen7 0 0 0 0 target7 := by
  exact verifyPlan 0 0 raw7 frozen7 0 0 0 0 target7 rfl rfl rfl rfl rfl rfl rfl rfl

def raw8 (i : Nat) : Nat := [][i]?.getD 0
def frozen8 (i : Nat) : Bool := [][i]?.getD false
def bad8 (i : Nat) : Bool := [][i]?.getD false
def missing8 (i : Nat) : Bool := [true, true, true][i]?.getD false
def locked8 (i : Nat) : Bool := [][i]?.getD false
theorem sheet_8 : RecordClaim 3 0 raw8 frozen8 0 3 0 0 3 0 3 false bad8 missing8 locked8 := by
  exact diagnose 3 0 raw8 frozen8 0 3 0 0 3 0 3 false bad8 missing8 locked8 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_8 : Price 3 0 raw8 frozen8 0 3 3 3 := by
  exact price 3 0 raw8 frozen8 0 3 3 3 rfl rfl rfl rfl rfl
def target8 (i : Nat) : Nat := [1, 2, 3][i]?.getD 0
theorem plan_8 : Plan 3 0 raw8 frozen8 0 3 0 3 target8 := by
  exact verifyPlan 3 0 raw8 frozen8 0 3 0 3 target8 rfl rfl rfl rfl rfl rfl rfl rfl

def raw9 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def frozen9 (i : Nat) : Bool := [false, false, false][i]?.getD false
def bad9 (i : Nat) : Bool := [true, true, true][i]?.getD false
def missing9 (i : Nat) : Bool := [true][i]?.getD false
def locked9 (i : Nat) : Bool := [false, false, false][i]?.getD false
theorem sheet_9 : RecordClaim 1 3 raw9 frozen9 3 0 0 3 1 3 1 false bad9 missing9 locked9 := by
  exact diagnose 1 3 raw9 frozen9 3 0 0 3 1 3 1 false bad9 missing9 locked9 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_9 : Price 1 3 raw9 frozen9 3 0 0 3 := by
  exact price 1 3 raw9 frozen9 3 0 0 3 rfl rfl rfl rfl rfl
def target9 (i : Nat) : Nat := [1, 2, 2][i]?.getD 0
theorem plan_9 : Plan 1 3 raw9 frozen9 3 0 3 0 target9 := by
  exact verifyPlan 1 3 raw9 frozen9 3 0 3 0 target9 rfl rfl rfl rfl rfl rfl rfl rfl

def raw10 (i : Nat) : Nat := [1, 2][i]?.getD 0
def frozen10 (i : Nat) : Bool := [true, true][i]?.getD false
def bad10 (i : Nat) : Bool := [false, false][i]?.getD false
def missing10 (i : Nat) : Bool := [false, false][i]?.getD false
def locked10 (i : Nat) : Bool := [false, false][i]?.getD false
theorem sheet_10 : RecordClaim 2 2 raw10 frozen10 0 0 0 0 0 0 0 false bad10 missing10 locked10 := by
  exact diagnose 2 2 raw10 frozen10 0 0 0 0 0 0 0 false bad10 missing10 locked10 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_10 : Price 2 2 raw10 frozen10 0 0 0 0 := by
  exact price 2 2 raw10 frozen10 0 0 0 0 rfl rfl rfl rfl rfl
def target10 (i : Nat) : Nat := [1, 2][i]?.getD 0
theorem plan_10 : Plan 2 2 raw10 frozen10 0 0 0 0 target10 := by
  exact verifyPlan 2 2 raw10 frozen10 0 0 0 0 target10 rfl rfl rfl rfl rfl rfl rfl rfl

def raw11 (i : Nat) : Nat := [0][i]?.getD 0
def frozen11 (i : Nat) : Bool := [true][i]?.getD false
def bad11 (i : Nat) : Bool := [true][i]?.getD false
def missing11 (i : Nat) : Bool := [][i]?.getD false
def locked11 (i : Nat) : Bool := [true][i]?.getD false
theorem sheet_11 : RecordClaim 0 1 raw11 frozen11 0 0 5 0 0 1 0 true bad11 missing11 locked11 := by
  exact diagnose 0 1 raw11 frozen11 0 0 5 0 0 1 0 true bad11 missing11 locked11 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_11 : ∀i j, ¬Allows 0 1 raw11 frozen11 i j := by
  exact impossible 0 1 raw11 frozen11 rfl

def raw12 (i : Nat) : Nat := [1, 2, 3, 4, 4, 6, 2, 7][i]?.getD 0
def frozen12 (i : Nat) : Bool := [false, false, false, false, false, false, false, false][i]?.getD false
def bad12 (i : Nat) : Bool := [false, false, false, false, false, false, false, false][i]?.getD false
def missing12 (i : Nat) : Bool := [false, false, false, false, true, false][i]?.getD false
def locked12 (i : Nat) : Bool := [false, false, false, false, false, false, false, false][i]?.getD false
theorem sheet_12 : RecordClaim 6 8 raw12 frozen12 1 0 0 8 6 0 1 false bad12 missing12 locked12 := by
  exact diagnose 6 8 raw12 frozen12 1 0 0 8 6 0 1 false bad12 missing12 locked12 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_12 : Price 6 8 raw12 frozen12 0 0 1 1 := by
  exact price 6 8 raw12 frozen12 0 0 1 1 rfl rfl rfl rfl rfl
def target12 (i : Nat) : Nat := [1, 2, 3, 4, 5, 6, 2, 7][i]?.getD 0
theorem plan_12 : Plan 6 8 raw12 frozen12 1 0 1 0 target12 := by
  exact verifyPlan 6 8 raw12 frozen12 1 0 1 0 target12 rfl rfl rfl rfl rfl rfl rfl rfl

def raw13 (i : Nat) : Nat := [0, 0, 4, 4][i]?.getD 0
def frozen13 (i : Nat) : Bool := [true, true, true, true][i]?.getD false
def bad13 (i : Nat) : Bool := [true, true, false, false][i]?.getD false
def missing13 (i : Nat) : Bool := [true, true, true][i]?.getD false
def locked13 (i : Nat) : Bool := [true, true, false, false][i]?.getD false
theorem sheet_13 : RecordClaim 3 4 raw13 frozen13 1 2 7 0 3 2 3 true bad13 missing13 locked13 := by
  exact diagnose 3 4 raw13 frozen13 1 2 7 0 3 2 3 true bad13 missing13 locked13 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_13 : ∀i j, ¬Allows 3 4 raw13 frozen13 i j := by
  exact impossible 3 4 raw13 frozen13 rfl
