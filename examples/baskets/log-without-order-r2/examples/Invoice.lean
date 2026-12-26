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
def order0_12 (i : Nat) : Nat := [3, 4, 0, 2, 1][i]?.getD 0
theorem path_0_12 : Specific 4 1 5 raw0 keep0 order0_12 12 := by
  exact specific 4 1 5 raw0 keep0 order0_12 12 rfl rfl rfl

def raw1 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def keep1 (i : Nat) : Bool := [false, false, true, true, false][i]?.getD false
theorem outcome_1 : Report 4 1 5 raw1 keep1 true 70 := by
  exact report 4 1 5 raw1 keep1 true 70 rfl rfl
def first1 (i : Nat) : Nat := [16, 24, 14, 0, 16][i]?.getD 0
theorem branches_1 : Covers 4 1 5 raw1 keep1 ∧ Agree 5 first1 (firstCounts 4 1 5 raw1 keep1) := by
  exact starts 4 1 5 raw1 keep1 first1 rfl rfl
def order1_35 (i : Nat) : Nat := [1, 4, 0, 3, 2][i]?.getD 0
theorem path_1_35 : Specific 4 1 5 raw1 keep1 order1_35 35 := by
  exact specific 4 1 5 raw1 keep1 order1_35 35 rfl rfl rfl

def raw2 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def keep2 (i : Nat) : Bool := [false, true, true, false, true][i]?.getD false
theorem outcome_2 : Report 4 1 5 raw2 keep2 true 25 := by
  exact report 4 1 5 raw2 keep2 true 25 rfl rfl
def first2 (i : Nat) : Nat := [8, 0, 5, 12, 0][i]?.getD 0
theorem branches_2 : Covers 4 1 5 raw2 keep2 ∧ Agree 5 first2 (firstCounts 4 1 5 raw2 keep2) := by
  exact starts 4 1 5 raw2 keep2 first2 rfl rfl
def order2_12 (i : Nat) : Nat := [2, 3, 1, 0, 4][i]?.getD 0
theorem path_2_12 : Specific 4 1 5 raw2 keep2 order2_12 12 := by
  exact specific 4 1 5 raw2 keep2 order2_12 12 rfl rfl rfl

def raw3 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def keep3 (i : Nat) : Bool := [true, true, true, false, false][i]?.getD false
theorem outcome_3 : Report 4 2 5 raw3 keep3 false 0 := by
  exact report 4 2 5 raw3 keep3 false 0 rfl rfl

def raw4 (i x : Nat) : Bool := ([[]][i]?.getD [])[x]?.getD false
def keep4 (i : Nat) : Bool := [false][i]?.getD false
theorem outcome_4 : Report 0 0 1 raw4 keep4 false 0 := by
  exact report 0 0 1 raw4 keep4 false 0 rfl rfl

def raw5 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
def keep5 (i : Nat) : Bool := [][i]?.getD false
theorem outcome_5 : Report 0 0 0 raw5 keep5 true 1 := by
  exact report 0 0 0 raw5 keep5 true 1 rfl rfl
def order5_0 (i : Nat) : Nat := [][i]?.getD 0
theorem path_5_0 : Specific 0 0 0 raw5 keep5 order5_0 0 := by
  exact specific 0 0 0 raw5 keep5 order5_0 0 rfl rfl rfl

def raw6 (i x : Nat) : Bool := ([[], []][i]?.getD [])[x]?.getD false
def keep6 (i : Nat) : Bool := [true, true][i]?.getD false
theorem outcome_6 : Report 0 0 2 raw6 keep6 true 0 := by
  exact report 0 0 2 raw6 keep6 true 0 rfl rfl
def first6 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem branches_6 : Covers 0 0 2 raw6 keep6 ∧ Agree 2 first6 (firstCounts 0 0 2 raw6 keep6) := by
  exact starts 0 0 2 raw6 keep6 first6 rfl rfl

def raw7 (i x : Nat) : Bool := ([[], [], []][i]?.getD [])[x]?.getD false
def keep7 (i : Nat) : Bool := [false, true, false][i]?.getD false
theorem outcome_7 : Report 0 4 3 raw7 keep7 true 2 := by
  exact report 0 4 3 raw7 keep7 true 2 rfl rfl
def first7 (i : Nat) : Nat := [1, 0, 1][i]?.getD 0
theorem branches_7 : Covers 0 4 3 raw7 keep7 ∧ Agree 3 first7 (firstCounts 0 4 3 raw7 keep7) := by
  exact starts 0 4 3 raw7 keep7 first7 rfl rfl
def order7_1 (i : Nat) : Nat := [2, 0, 1][i]?.getD 0
theorem path_7_1 : Specific 0 4 3 raw7 keep7 order7_1 1 := by
  exact specific 0 4 3 raw7 keep7 order7_1 1 rfl rfl rfl

def raw8 (i x : Nat) : Bool := ([[false, true, false], [false, true, true], [true, false, false]][i]?.getD [])[x]?.getD false
def keep8 (i : Nat) : Bool := [false, true, true][i]?.getD false
theorem outcome_8 : Report 3 1 3 raw8 keep8 true 3 := by
  exact report 3 1 3 raw8 keep8 true 3 rfl rfl
def first8 (i : Nat) : Nat := [2, 0, 1][i]?.getD 0
theorem branches_8 : Covers 3 1 3 raw8 keep8 ∧ Agree 3 first8 (firstCounts 3 1 3 raw8 keep8) := by
  exact starts 3 1 3 raw8 keep8 first8 rfl rfl
def order8_1 (i : Nat) : Nat := [0, 2, 1][i]?.getD 0
theorem path_8_1 : Specific 3 1 3 raw8 keep8 order8_1 1 := by
  exact specific 3 1 3 raw8 keep8 order8_1 1 rfl rfl rfl

def raw9 (i x : Nat) : Bool := ([[false, false], [true, true]][i]?.getD [])[x]?.getD false
def keep9 (i : Nat) : Bool := [true, false][i]?.getD false
theorem outcome_9 : Report 2 0 2 raw9 keep9 true 1 := by
  exact report 2 0 2 raw9 keep9 true 1 rfl rfl
def first9 (i : Nat) : Nat := [0, 1][i]?.getD 0
theorem branches_9 : Covers 2 0 2 raw9 keep9 ∧ Agree 2 first9 (firstCounts 2 0 2 raw9 keep9) := by
  exact starts 2 0 2 raw9 keep9 first9 rfl rfl
def order9_0 (i : Nat) : Nat := [1, 0][i]?.getD 0
theorem path_9_0 : Specific 2 0 2 raw9 keep9 order9_0 0 := by
  exact specific 2 0 2 raw9 keep9 order9_0 0 rfl rfl rfl

def raw10 (i x : Nat) : Bool := ([[false, true], [true, false]][i]?.getD [])[x]?.getD false
def keep10 (i : Nat) : Bool := [true, true][i]?.getD false
theorem outcome_10 : Report 2 2 2 raw10 keep10 true 2 := by
  exact report 2 2 2 raw10 keep10 true 2 rfl rfl
def first10 (i : Nat) : Nat := [1, 1][i]?.getD 0
theorem branches_10 : Covers 2 2 2 raw10 keep10 ∧ Agree 2 first10 (firstCounts 2 2 2 raw10 keep10) := by
  exact starts 2 2 2 raw10 keep10 first10 rfl rfl
def order10_1 (i : Nat) : Nat := [1, 0][i]?.getD 0
theorem path_10_1 : Specific 2 2 2 raw10 keep10 order10_1 1 := by
  exact specific 2 2 2 raw10 keep10 order10_1 1 rfl rfl rfl
