import RuleBook
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook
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

def RowsMatch (t m : Nat) (d e : Menu) := ∀ i,i<m → ∀ x,x<t → d i x=e i x

private theorem transport {t k m : Nat} {d e : Menu} {r : View} {f : Mark}
    (same : RowsMatch t m d e) (ord : Order m r) (ends : Ends t k m d r f) : Ends t k m e r f := by
  have swap : ∀j,j<m → ∀a,Accept t d j a ↔ Accept t e j a := by
    intro j l a
    constructor <;> intro h x hx take
    · unfold Support;rw [← same j l x hx];exact h x hx take
    · unfold Support;rw [same j l x hx];exact h x hx take
  obtain ⟨cover,why⟩ := (receipt_law _ _ _ _ _ _ ord).mp ends
  apply (receipt_law _ _ _ _ _ _ ord).mpr
  constructor
  · rintro a l ⟨j,hj,p⟩
    obtain ⟨i,hi,on,ok⟩ := cover a l ⟨j,hj,(swap _ hj a).mpr p⟩
    exact ⟨i,hi,on,(swap _ hi a).mp ok⟩
  · intro i li on
    obtain ⟨a,⟨l,pass,sole⟩,time⟩ := why i li on
    exact ⟨a,⟨l,(swap _ li a).mp pass,
      fun j hj ne v => sole j hj ne ((swap _ hj a).mpr v)⟩,
      fun j hj ne v => time j hj ne ((swap _ hj a).mpr v)⟩

def sheetOK (t k m : Nat) (d : Menu) (p : View) :=
  allTests m (fun j => lower (p j) (Ways t k)) &&
    allTests (m+1) (fun i => allTests t (fun x => d i x == Copies t k p i x))
def clockOK (m : Nat) (w r : View) :=
  allTests m (fun j => lower (r j) m && (sameN (w (r j)) j && sameN (r (w j)) j))

def ContextOK (t k m : Nat) (d : Menu) (p w r : View) :=
  Fits m (Ways t k) p ∧ RowsMatch t (m+1) d (Copies t k p) ∧ Order (m+1) r ∧
    ∀j,j<m+1 → w (r j)=j ∧ r (w j)=j

theorem capture (t k m : Nat) (d : Menu) (p w r : View)
    (a : sheetOK t k m d p=true) (b : clockOK (m+1) w r=true) : ContextOK t k m d p w r := by
  obtain ⟨y,q⟩ := (Bool.and_eq_true _ _).mp a
  have h : ∀i,i<m+1 → r i<m+1 ∧ w (r i)=i ∧ r (w i)=i := by
    intro i l
    have z := (allTests_iff _ _).mp b i l
    simp only [Bool.and_eq_true,sameN,lower] at z
    exact ⟨of_decide_eq_true z.1,of_decide_eq_true z.2.1,of_decide_eq_true z.2.2⟩
  refine ⟨fun j l => (show p j<Ways t k from of_decide_eq_true ((allTests_iff _ _).mp y _ l)),?_,
    ⟨fun j l => (h j l).1,?_⟩,fun j l => (h j l).2⟩
  · intro i hi x hx
    exact eq_of_beq ((allTests_iff _ _).mp ((allTests_iff _ _).mp q _ hi) _ hx)
  · intro i j hi hj eq
    exact Eq.trans (h _ hi).2.1.symm (Eq.trans (congrArg w eq) (h _ hj).2.1)

def Review (t k m : Nat) (d : Menu) (p r : View) (q z : Nat) (valid : Bool) :=
  (∀h, Lists (m+1) h (Line t k m p) ↔ q≤h) ∧
  (∀h, Lists (m+1) h (Missed t k m p r) ↔ z≤h) ∧
  (Ends t k (m+1) d r FirstOnly ↔ valid=true)

theorem totals {t k m : Nat} {d : Menu} {p w r : View} (ctx : ContextOK t k m d p w r)
    (q z : Nat) (valid : Bool) (cost : Total (Ways t k) m p AllRows=q)
    (miss : Total (Ways t k) m p (Late r)=z) (bit : sameN z 0=valid) :
    Review t k m d p r q z valid := by
  obtain ⟨fit,same,ord,_⟩ := ctx
  subst q;subst z;subst valid
  refine ⟨fun h => price_law t k m p h fit,
    fun h => space_law _ _ _ _ h (missing_law t k m p r fit),?_⟩
  exact Iff.trans ⟨transport same ord,transport (fun i l x u => (same i l x u).symm) ord⟩
    (Iff.trans (decision_law _ _ _ _ _ fit ord) ⟨fun e => decide_eq_true e,of_decide_eq_true⟩)

def rowOK (n m : Nat) (p : View) (a : Mark) (w : View) (s : Mark) :=
  allTests n (fun b => lower (w b) m && Blocks p a b (w b)) &&
  (!s 0 && allTests m (fun j => s (j+1) == sameN (w (p j)) j))

theorem address (n m : Nat) (p : View) (a : Mark) (w : View) (s : Mark) (z : Nat)
    (valid : rowOK n m p a w s=true) (e : Serial n m (Blocks p a) w=z) :
    Page n m p a z s := by
  simp only [rowOK,Bool.and_eq_true,allTests_iff] at valid
  refine ⟨w,?_,e,(show s 0=false by simpa using valid.2.1),?_⟩
  · intro b hb
    have x := valid.1 b hb
    exact ⟨show w b<m from of_decide_eq_true x.1,x.2⟩
  · intro j hj
    have y := eq_of_beq (valid.2.2 j hj)
    change s (j+1)=true ↔ w (p j)=j
    rw [y];exact ⟨of_decide_eq_true,fun eq => decide_eq_true eq⟩

def Dispute (t k m : Nat) (d : Menu) (p r : View) (s : Mark) (trail : View) :=
  let a := Avoid (m+1) FirstOnly 0 s
  Missed t k m p r s ∧ Order (m+1) a ∧ (∀j,j<m+1 → trail (a j)=j ∧ a (trail j)=j) ∧
  ¬Ends t k (m+1) d a FirstOnly ∧ ∀u,Line t k m p u →
    (Missed t k m p a u ↔ EqualOn (m+1) s u)

theorem challenge {t k m : Nat} {d : Menu} {p w r : View} (ctx : ContextOK t k m d p w r)
    {z y : Nat} {s : Mark} (all : Page (Ways t k) m p AllRows z s)
    (late : Page (Ways t k) m p (Late r) y s) (trail : View)
    (chk : clockOK (m+1) trail (Avoid (m+1) FirstOnly 0 s)=true) :
    Dispute t k m d p r s trail := by
  obtain ⟨fit,same,_⟩ := ctx
  obtain ⟨ord,bad,unique⟩ := challenge_law _ _ _ _ _ _ fit all
  refine ⟨((missing_law _ _ _ _ _ fit).1 _ _ late).2,ord,?_,
    fun ok => bad (transport same ord ok),?_⟩
  · intro j l
    have a := (Bool.and_eq_true _ _).mp ((allTests_iff _ _).mp chk j l)
    have e := (Bool.and_eq_true _ _).mp a.2
    exact ⟨of_decide_eq_true e.1,of_decide_eq_true e.2⟩
  · intro u law
    exact ⟨fun h => (unique _ law).mp h.2,fun e => ⟨law,(unique _ law).mpr e⟩⟩

def completeOK (n m : Nat) (p r : View) (b : Nat) :=
  lower b n && allTests m (fun j => !(sameN (p j) b) || lower (r (j+1)) (r 0))

theorem complete (n m : Nat) (p r : View) (b : Nat) (e : completeOK n m p r b=true) :
    b<n ∧ ∀j,j<m → p j=b → r (j+1)<r 0 := by
  have a := (Bool.and_eq_true _ _).mp e
  refine ⟨of_decide_eq_true a.1,?_⟩
  intro j l eq
  have v := (allTests_iff _ _).mp a.2 j l
  simp [sameN,eq,lower] at v
  exact v

def raw0 (i x : Nat) : Bool := ([[false, false, false], [false, true, true], [true, false, true], [true, true, false], [false, true, true], [true, false, true], [true, true, false]][i]?.getD [])[x]?.getD false
def block0 (i : Nat) : Nat := [0, 1, 2, 0, 1, 2][i]?.getD 0
def order0 (i : Nat) : Nat := [2, 0, 1, 3, 4, 5, 6][i]?.getD 0
def time0 (i : Nat) : Nat := [1, 2, 0, 3, 4, 5, 6][i]?.getD 0
theorem input_0 : ContextOK 3 1 6 raw0 block0 order0 time0 := by
  exact capture 3 1 6 raw0 block0 order0 time0 rfl rfl
theorem report_0 : Review 3 1 6 raw0 block0 time0 8 4 false := by
  exact totals input_0 8 4 false rfl rfl rfl
def pick0_0 (i : Nat) : Nat := [0, 4, 2][i]?.getD 0
def group0_0 (i : Nat) : Bool := [false, true, false, true, false, true, false][i]?.getD false
def probe0_0 (i : Nat) : Nat := [2, 4, 6, 0, 1, 3, 5][i]?.getD 0
theorem whole_0_0 : Page 3 6 block0 AllRows 2 group0_0 := by
  exact address 3 6 block0 AllRows pick0_0 group0_0 2 rfl rfl
theorem part_0_0 : Page 3 6 block0 (Late time0) 0 group0_0 := by
  exact address 3 6 block0 (Late time0) pick0_0 group0_0 0 rfl rfl
theorem dispute_0_0 : Dispute 3 1 6 raw0 block0 time0 group0_0 probe0_0 := by
  exact challenge input_0 whole_0_0 part_0_0 probe0_0 rfl
def pick0_1 (i : Nat) : Nat := [3, 4, 2][i]?.getD 0
def group0_1 (i : Nat) : Bool := [false, false, false, true, true, true, false][i]?.getD false
def probe0_1 (i : Nat) : Nat := [1, 2, 6, 0, 3, 4, 5][i]?.getD 0
theorem whole_0_1 : Page 3 6 block0 AllRows 6 group0_1 := by
  exact address 3 6 block0 AllRows pick0_1 group0_1 6 rfl rfl
theorem part_0_1 : Page 3 6 block0 (Late time0) 2 group0_1 := by
  exact address 3 6 block0 (Late time0) pick0_1 group0_1 2 rfl rfl
theorem dispute_0_1 : Dispute 3 1 6 raw0 block0 time0 group0_1 probe0_1 := by
  exact challenge input_0 whole_0_1 part_0_1 probe0_1 rfl
