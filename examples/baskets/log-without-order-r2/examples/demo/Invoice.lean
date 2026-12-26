import ForgottenOrder
open RunNames LineItems EveryQuote DecisionTime OmissionClock MissingFactors ForgottenOrder
set_option maxRecDepth 8192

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

def Report (t k m : Nat) (d : Menu) (f : Mark) (guard : Bool) (z : Nat) :=
  (guard=true ↔ Covers t k m d f) ∧ Answer t k m d f=z ∧
  (∀ w,Explains t k m d f w → Start t k m d f w<z) ∧
  ∀ y,y<z → ∃ w, Explains t k m d f w ∧ Start t k m d f w=y ∧
    ∀ v,Explains t k m d f v → Start t k m d f v=y → Agree m w v

theorem report (t k m : Nat) (d : Menu) (f : Mark) (g : Bool) (z : Nat)
    (h : Checked t k m d f=g) (e : Answer t k m d f=z) : Report t k m d f g z := by
  subst g;subst z
  exact ⟨check_law _ _ _ _ _,rfl,answer_law _ _ _ _ _⟩

def walkB (m : Nat) (g : Rule) : Nat → Mark → View → Bool
  | 0,_,_ => true
  | q+1,s,w => decide (w 0<m) && (g s (w 0) && walkB m g q (Take s (w 0)) (Tail w))

private theorem visit (m : Nat) (g : Rule) (q : Nat) (s : Mark) (w : View)
    (h : walkB m g q s w=true) : Path m g q s w := by
  induction q generalizing s w with
  | zero => exact True.intro
  | succ q ih =>
    simp only [walkB,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,h.2.1,ih _ _ h.2.2⟩

def Specific (t k m : Nat) (d : Menu) (f : Mark) (w : View) (z : Nat) :=
  Explains t k m d f w ∧ Start t k m d f w=z

theorem specific (t k m : Nat) (d : Menu) (f : Mark) (w : View) (z : Nat)
    (h : Checked t k m d f=true)
    (v : walkB m (AllowedNext t k m d f) m Fresh w=true)
    (e : Start t k m d f w=z) : Specific t k m d f w z :=
  ⟨(walk_law _ _ _ _ _ _ ((check_law _ _ _ _ _).mp h)).mp (visit _ _ _ _ _ v),e⟩

def firstCounts (t k m : Nat) (d : Menu) (f : Mark) : View :=
  Branch (AllowedNext t k m d f) (Full t k m d f (m-1)) Fresh

theorem starts (t k m : Nat) (d : Menu) (f : Mark) (a : View)
    (v : Checked t k m d f=true)
    (e : allTests m (fun i => sameN (a i) (firstCounts t k m d f i))=true) :
    Covers t k m d f ∧ Agree m a (firstCounts t k m d f) := by
  refine ⟨(check_law _ _ _ _ _).mp v,?_⟩
  intro i hi
  exact show a i=firstCounts t k m d f i from of_decide_eq_true ((allTests_iff _ _).mp e i hi)

def raw0 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def keep0 (i : Nat) : Bool := [true, true, true, false, false][i]?.getD false
theorem outcome_0 : Report 4 1 5 raw0 keep0 true 25 := by
  exact report 4 1 5 raw0 keep0 true 25 rfl rfl
def first0 (i : Nat) : Nat := [0, 0, 5, 12, 8][i]?.getD 0
theorem branches_0 : Covers 4 1 5 raw0 keep0 ∧ Agree 5 first0 (firstCounts 4 1 5 raw0 keep0) := by
  exact starts 4 1 5 raw0 keep0 first0 rfl rfl
def order0_9 (i : Nat) : Nat := [3, 2, 4, 0, 1][i]?.getD 0
theorem path_0_9 : Specific 4 1 5 raw0 keep0 order0_9 9 := by
  exact specific 4 1 5 raw0 keep0 order0_9 9 rfl rfl rfl
