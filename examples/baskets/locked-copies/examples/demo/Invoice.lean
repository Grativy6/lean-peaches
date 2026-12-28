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
def frozen0 (i : Nat) : Bool := [true, true, false, false][i]?.getD false
def bad0 (i : Nat) : Bool := [false, false, false, true][i]?.getD false
def missing0 (i : Nat) : Bool := [false, false, true, true][i]?.getD false
def locked0 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
theorem sheet_0 : RecordClaim 4 4 raw0 frozen0 1 1 0 2 3 1 2 false bad0 missing0 locked0 := by
  exact diagnose 4 4 raw0 frozen0 1 1 0 2 3 1 2 false bad0 missing0 locked0 rfl rfl rfl rfl rfl rfl rfl rfl rfl
theorem status_0 : Price 4 4 raw0 frozen0 1 1 1 2 := by
  exact price 4 4 raw0 frozen0 1 1 1 2 rfl rfl rfl rfl rfl
def target0 (i : Nat) : Nat := [1, 1, 2, 3, 4][i]?.getD 0
theorem plan_0 : Plan 4 4 raw0 frozen0 1 1 1 1 target0 := by
  exact verifyPlan 4 4 raw0 frozen0 1 1 1 1 target0 rfl rfl rfl rfl rfl rfl rfl rfl
