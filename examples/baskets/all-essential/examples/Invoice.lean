import EveryQuote
open RunNames LineItems EveryQuote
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

def oneTest : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | x+1, p => oneTest x p || p x
private theorem oneTest_sound (n : Nat) (p : Nat → Bool) (yes : oneTest n p=true) :
    ∃i,i<n ∧ p i=true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [oneTest,Bool.or_eq_true] at yes
    rcases yes with u|u
    · obtain ⟨i,h,e⟩ := ih u
      exact ⟨i,by omega,e⟩
    · exact ⟨n,by omega,u⟩

def includes (t : Nat) (a b : Mark) := allTests t (fun x => !a x || b x)
private theorem includes_iff (t : Nat) (a b : Mark) : includes t a b=true ↔ EveryQuote.Sub t a b := by
  unfold includes
  rw [allTests_iff]
  constructor
  · intro ok x hx e
    have u : a x=true := e
    simpa [u,eqB,lit] using ok x hx
  · intro s x hx
    cases u : a x with
    | false => rfl
    | true => exact s _ hx u

def sublist (d : Menu) (f : View) : Menu := fun i => d (f i)

def retained (t k m : Nat) (d : Menu) (r : Nat) (f : View) (w : Menu) :=
  allTests r (fun i => decide (f i<m) &&
    (decide (size t (w i)≤k) &&
    (includes t (w i) (Support d (f i)) &&
      allTests r (fun j => sameN i j || !includes t (w i) (Support d (f j))))))
def complete (t k m : Nat) (d : Menu) (r : Nat) (f : View) :=
  allTests m (fun j => allTests (Ways t k) (fun b =>
    oneTest r (fun i => includes t (Trim t k d j b) (Support d (f i)))))

def Report (t k m : Nat) (d : Menu) (r : Nat) (f : View) (w : Menu) :=
  Fits r m f ∧ Same t k m d r (sublist d f) ∧ Irreducible t k r (sublist d f) ∧
    ∀ i,i<r → size t (w i)≤k ∧ Sole t r (sublist d f) i (w i)

theorem certify (t k m : Nat) (d : Menu) (r : Nat) (f : View) (w : Menu)
    (a : retained t k m d r f w=true) (b : complete t k m d r f=true) :
    Report t k m d r f w := by
  have q := (allTests_iff _ _).mp a
  have good : Fits r m f := fun i hi => show f i<m from of_decide_eq_true ((Bool.and_eq_true _ _).mp (q i hi)).1
  have sole : ∀ i,i<r → size t (w i)≤k ∧ Sole t r (sublist d f) i (w i) := by
    intro i hi
    have u := q i hi
    simp only [Bool.and_eq_true,decide_eq_true_eq] at u
    refine ⟨u.2.1,(includes_iff _ _ _).mp u.2.2.1,?_⟩
    intro j hj yes
    have alias := (allTests_iff _ _).mp u.2.2.2 j hj
    have v : includes t (w i) (Support d (f j))=true := (includes_iff _ _ _).mpr yes
    simp [v,sameN] at alias
    exact alias
  refine ⟨good,?_,fun i hi => ⟨w i,sole i hi⟩,sole⟩
  intro a small
  constructor
  · rintro ⟨j,hj,matches'⟩
    obtain ⟨c,hc,p⟩ := spread_law t k a small
    have yes := (allTests_iff _ _).mp ((allTests_iff _ _).mp b j hj) c hc
    obtain ⟨i,hi,hit⟩ := oneTest_sound _ _ yes
    refine ⟨i,hi,?_⟩
    intro x hx lit'
    exact (includes_iff _ _ _).mp hit x hx ((Bool.and_eq_true _ _).mpr ⟨p _ hx lit',matches' _ hx lit'⟩)
  · rintro ⟨i,hi,pass⟩
    exact ⟨f i,good _ hi,pass⟩

def source0 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[x]?.getD false
def retained0 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def marks0 (i x : Nat) : Bool := ([[false, true, false, false], [false, false, true, false], [false, false, false, true]][i]?.getD [])[x]?.getD false
theorem report_0 : Report 4 1 4 source0 3 retained0 marks0 := by
  exact certify 4 1 4 source0 3 retained0 marks0 rfl rfl

def source1 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[x]?.getD false
def retained1 (i : Nat) : Nat := [2, 3][i]?.getD 0
def marks1 (i x : Nat) : Bool := ([[true, false, false, false], [false, true, false, false]][i]?.getD [])[x]?.getD false
theorem report_1 : Report 4 1 4 source1 2 retained1 marks1 := by
  exact certify 4 1 4 source1 2 retained1 marks1 rfl rfl

def source2 (i x : Nat) : Bool := ([[false, false, false, false], [false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true], [true, false, true, false], [true, true, false, false]][i]?.getD [])[x]?.getD false
def retained2 (i : Nat) : Nat := [1, 2, 3, 4, 5, 6][i]?.getD 0
def marks2 (i x : Nat) : Bool := ([[true, true, false, false], [true, false, true, false], [true, false, false, true], [false, true, true, false], [false, true, false, true], [false, false, true, true]][i]?.getD [])[x]?.getD false
theorem report_2 : Report 4 2 7 source2 6 retained2 marks2 := by
  exact certify 4 2 7 source2 6 retained2 marks2 rfl rfl

def source3 (i x : Nat) : Bool := ([[false, false, false, false], [false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true], [true, false, true, false], [true, true, false, false]][i]?.getD [])[x]?.getD false
def retained3 (i : Nat) : Nat := [0][i]?.getD 0
def marks3 (i x : Nat) : Bool := ([[false, false, false, false]][i]?.getD [])[x]?.getD false
theorem report_3 : Report 4 2 7 source3 1 retained3 marks3 := by
  exact certify 4 2 7 source3 1 retained3 marks3 rfl rfl

def source4 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[x]?.getD false
def retained4 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
def marks4 (i x : Nat) : Bool := ([[true, true, false, false], [true, false, true, false], [false, false, false, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
theorem report_4 : Report 4 2 4 source4 4 retained4 marks4 := by
  exact certify 4 2 4 source4 4 retained4 marks4 rfl rfl

def source5 (i x : Nat) : Bool := ([[false, true, true], [true, false, true], [true, true, false]][i]?.getD [])[x]?.getD false
def retained5 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def marks5 (i x : Nat) : Bool := ([[true, false, false], [false, true, false], [false, false, true]][i]?.getD [])[x]?.getD false
theorem report_5 : Report 3 1 3 source5 3 retained5 marks5 := by
  exact certify 3 1 3 source5 3 retained5 marks5 rfl rfl

def source6 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
def retained6 (i : Nat) : Nat := [][i]?.getD 0
def marks6 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem report_6 : Report 0 0 0 source6 0 retained6 marks6 := by
  exact certify 0 0 0 source6 0 retained6 marks6 rfl rfl

def source7 (i x : Nat) : Bool := ([[], []][i]?.getD [])[x]?.getD false
def retained7 (i : Nat) : Nat := [1][i]?.getD 0
def marks7 (i x : Nat) : Bool := ([[]][i]?.getD [])[x]?.getD false
theorem report_7 : Report 0 7 2 source7 1 retained7 marks7 := by
  exact certify 0 7 2 source7 1 retained7 marks7 rfl rfl

def source8 (i x : Nat) : Bool := ([[false, true], [true, false], [true, true]][i]?.getD [])[x]?.getD false
def retained8 (i : Nat) : Nat := [1][i]?.getD 0
def marks8 (i x : Nat) : Bool := ([[false, false]][i]?.getD [])[x]?.getD false
theorem report_8 : Report 2 0 3 source8 1 retained8 marks8 := by
  exact certify 2 0 3 source8 1 retained8 marks8 rfl rfl

def source9 (i x : Nat) : Bool := ([[false, true], [true, false], [true, true]][i]?.getD [])[x]?.getD false
def retained9 (i : Nat) : Nat := [0, 1][i]?.getD 0
def marks9 (i x : Nat) : Bool := ([[true, false], [false, true]][i]?.getD [])[x]?.getD false
theorem report_9 : Report 2 3 3 source9 2 retained9 marks9 := by
  exact certify 2 3 3 source9 2 retained9 marks9 rfl rfl

def source10 (i x : Nat) : Bool := ([[true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false], [false, false, false, true, false], [false, false, false, false, true]][i]?.getD [])[x]?.getD false
def retained10 (i : Nat) : Nat := [2, 3, 4][i]?.getD 0
def marks10 (i x : Nat) : Bool := ([[false, false, false, true, true], [false, false, true, false, true], [false, false, true, true, false]][i]?.getD [])[x]?.getD false
theorem report_10 : Report 5 2 5 source10 3 retained10 marks10 := by
  exact certify 5 2 5 source10 3 retained10 marks10 rfl rfl
