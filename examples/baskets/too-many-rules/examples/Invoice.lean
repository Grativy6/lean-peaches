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

def raw1 (i x : Nat) : Bool := ([[false, false, false], [false, true, true], [true, false, true], [true, true, false], [false, true, true], [true, false, true], [true, true, false]][i]?.getD [])[x]?.getD false
def block1 (i : Nat) : Nat := [0, 1, 2, 0, 1, 2][i]?.getD 0
def order1 (i : Nat) : Nat := [1, 4, 0, 2, 3, 5, 6][i]?.getD 0
def time1 (i : Nat) : Nat := [2, 0, 3, 4, 1, 5, 6][i]?.getD 0
theorem input_1 : ContextOK 3 1 6 raw1 block1 order1 time1 := by
  exact capture 3 1 6 raw1 block1 order1 time1 rfl rfl
theorem report_1 : Review 3 1 6 raw1 block1 time1 8 0 true := by
  exact totals input_1 8 0 true rfl rfl rfl
theorem clear_1 : 0 < 3 ∧ ∀i,i<6 → block1 i=0 → time1 (i+1)<time1 0 := by
  exact complete 3 6 block1 time1 0 rfl

def raw2 (i x : Nat) : Bool := ([[false, false, false], [false, true, true], [true, false, true], [true, true, false], [false, true, true], [true, false, true], [true, true, false]][i]?.getD [])[x]?.getD false
def block2 (i : Nat) : Nat := [0, 1, 2, 0, 1, 2][i]?.getD 0
def order2 (i : Nat) : Nat := [1, 2, 3, 0, 4, 5, 6][i]?.getD 0
def time2 (i : Nat) : Nat := [3, 0, 1, 2, 4, 5, 6][i]?.getD 0
theorem input_2 : ContextOK 3 1 6 raw2 block2 order2 time2 := by
  exact capture 3 1 6 raw2 block2 order2 time2 rfl rfl
theorem report_2 : Review 3 1 6 raw2 block2 time2 8 1 false := by
  exact totals input_2 8 1 false rfl rfl rfl
def pick2_0 (i : Nat) : Nat := [3, 4, 5][i]?.getD 0
def group2_0 (i : Nat) : Bool := [false, false, false, false, true, true, true][i]?.getD false
def probe2_0 (i : Nat) : Nat := [1, 2, 3, 0, 4, 5, 6][i]?.getD 0
theorem whole_2_0 : Page 3 6 block2 AllRows 7 group2_0 := by
  exact address 3 6 block2 AllRows pick2_0 group2_0 7 rfl rfl
theorem part_2_0 : Page 3 6 block2 (Late time2) 0 group2_0 := by
  exact address 3 6 block2 (Late time2) pick2_0 group2_0 0 rfl rfl
theorem dispute_2_0 : Dispute 3 1 6 raw2 block2 time2 group2_0 probe2_0 := by
  exact challenge input_2 whole_2_0 part_2_0 probe2_0 rfl

def raw3 (i x : Nat) : Bool := ([[false, false, false], [false, true, true], [true, false, true], [true, true, false], [false, true, true], [true, false, true], [true, true, false]][i]?.getD [])[x]?.getD false
def block3 (i : Nat) : Nat := [0, 1, 2, 0, 1, 2][i]?.getD 0
def order3 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6][i]?.getD 0
def time3 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6][i]?.getD 0
theorem input_3 : ContextOK 3 1 6 raw3 block3 order3 time3 := by
  exact capture 3 1 6 raw3 block3 order3 time3 rfl rfl
theorem report_3 : Review 3 1 6 raw3 block3 time3 8 8 false := by
  exact totals input_3 8 8 false rfl rfl rfl
def pick3_0 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def group3_0 (i : Nat) : Bool := [false, true, true, true, false, false, false][i]?.getD false
def probe3_0 (i : Nat) : Nat := [4, 5, 6, 0, 1, 2, 3][i]?.getD 0
theorem whole_3_0 : Page 3 6 block3 AllRows 0 group3_0 := by
  exact address 3 6 block3 AllRows pick3_0 group3_0 0 rfl rfl
theorem part_3_0 : Page 3 6 block3 (Late time3) 0 group3_0 := by
  exact address 3 6 block3 (Late time3) pick3_0 group3_0 0 rfl rfl
theorem dispute_3_0 : Dispute 3 1 6 raw3 block3 time3 group3_0 probe3_0 := by
  exact challenge input_3 whole_3_0 part_3_0 probe3_0 rfl
def pick3_1 (i : Nat) : Nat := [3, 4, 5][i]?.getD 0
def group3_1 (i : Nat) : Bool := [false, false, false, false, true, true, true][i]?.getD false
def probe3_1 (i : Nat) : Nat := [1, 2, 3, 0, 4, 5, 6][i]?.getD 0
theorem whole_3_1 : Page 3 6 block3 AllRows 7 group3_1 := by
  exact address 3 6 block3 AllRows pick3_1 group3_1 7 rfl rfl
theorem part_3_1 : Page 3 6 block3 (Late time3) 7 group3_1 := by
  exact address 3 6 block3 (Late time3) pick3_1 group3_1 7 rfl rfl
theorem dispute_3_1 : Dispute 3 1 6 raw3 block3 time3 group3_1 probe3_1 := by
  exact challenge input_3 whole_3_1 part_3_1 probe3_1 rfl

def raw4 (i x : Nat) : Bool := ([[false, false, false], [true, false, false], [false, true, false], [false, false, true], [false, false, true], [false, true, false]][i]?.getD [])[x]?.getD false
def block4 (i : Nat) : Nat := [2, 1, 0, 0, 1][i]?.getD 0
def order4 (i : Nat) : Nat := [1, 2, 4, 0, 3, 5][i]?.getD 0
def time4 (i : Nat) : Nat := [3, 0, 1, 4, 2, 5][i]?.getD 0
theorem input_4 : ContextOK 3 2 5 raw4 block4 order4 time4 := by
  exact capture 3 2 5 raw4 block4 order4 time4 rfl rfl
theorem report_4 : Review 3 2 5 raw4 block4 time4 4 0 true := by
  exact totals input_4 4 0 true rfl rfl rfl
theorem clear_4 : 2 < 3 ∧ ∀i,i<5 → block4 i=2 → time4 (i+1)<time4 0 := by
  exact complete 3 5 block4 time4 2 rfl

def raw5 (i x : Nat) : Bool := ([[false, false], [false, true], [true, false], [false, true], [true, false], [true, false]][i]?.getD [])[x]?.getD false
def block5 (i : Nat) : Nat := [0, 1, 0, 1, 1][i]?.getD 0
def order5 (i : Nat) : Nat := [1, 0, 2, 3, 4, 5][i]?.getD 0
def time5 (i : Nat) : Nat := [1, 0, 2, 3, 4, 5][i]?.getD 0
theorem input_5 : ContextOK 2 1 5 raw5 block5 order5 time5 := by
  exact capture 2 1 5 raw5 block5 order5 time5 rfl rfl
theorem report_5 : Review 2 1 5 raw5 block5 time5 6 3 false := by
  exact totals input_5 6 3 false rfl rfl rfl
def pick5_0 (i : Nat) : Nat := [2, 1][i]?.getD 0
def group5_0 (i : Nat) : Bool := [false, false, true, true, false, false][i]?.getD false
def probe5_0 (i : Nat) : Nat := [1, 4, 5, 0, 2, 3][i]?.getD 0
theorem whole_5_0 : Page 2 5 block5 AllRows 3 group5_0 := by
  exact address 2 5 block5 AllRows pick5_0 group5_0 3 rfl rfl
theorem part_5_0 : Page 2 5 block5 (Late time5) 0 group5_0 := by
  exact address 2 5 block5 (Late time5) pick5_0 group5_0 0 rfl rfl
theorem dispute_5_0 : Dispute 2 1 5 raw5 block5 time5 group5_0 probe5_0 := by
  exact challenge input_5 whole_5_0 part_5_0 probe5_0 rfl
def pick5_1 (i : Nat) : Nat := [2, 4][i]?.getD 0
def group5_1 (i : Nat) : Bool := [false, false, false, true, false, true][i]?.getD false
def probe5_1 (i : Nat) : Nat := [1, 2, 4, 0, 3, 5][i]?.getD 0
theorem whole_5_1 : Page 2 5 block5 AllRows 5 group5_1 := by
  exact address 2 5 block5 AllRows pick5_1 group5_1 5 rfl rfl
theorem part_5_1 : Page 2 5 block5 (Late time5) 2 group5_1 := by
  exact address 2 5 block5 (Late time5) pick5_1 group5_1 2 rfl rfl
theorem dispute_5_1 : Dispute 2 1 5 raw5 block5 time5 group5_1 probe5_1 := by
  exact challenge input_5 whole_5_1 part_5_1 probe5_1 rfl

def raw6 (i x : Nat) : Bool := ([[false, false], [false, true], [false, true]][i]?.getD [])[x]?.getD false
def block6 (i : Nat) : Nat := [0, 0][i]?.getD 0
def order6 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def time6 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
theorem input_6 : ContextOK 2 1 2 raw6 block6 order6 time6 := by
  exact capture 2 1 2 raw6 block6 order6 time6 rfl rfl
theorem report_6 : Review 2 1 2 raw6 block6 time6 0 0 true := by
  exact totals input_6 0 0 true rfl rfl rfl
theorem clear_6 : 1 < 2 ∧ ∀i,i<2 → block6 i=1 → time6 (i+1)<time6 0 := by
  exact complete 2 2 block6 time6 1 rfl

def raw7 (i x : Nat) : Bool := ([[]][i]?.getD [])[x]?.getD false
def block7 (i : Nat) : Nat := [][i]?.getD 0
def order7 (i : Nat) : Nat := [0][i]?.getD 0
def time7 (i : Nat) : Nat := [0][i]?.getD 0
theorem input_7 : ContextOK 0 0 0 raw7 block7 order7 time7 := by
  exact capture 0 0 0 raw7 block7 order7 time7 rfl rfl
theorem report_7 : Review 0 0 0 raw7 block7 time7 0 0 true := by
  exact totals input_7 0 0 true rfl rfl rfl
theorem clear_7 : 0 < 1 ∧ ∀i,i<0 → block7 i=0 → time7 (i+1)<time7 0 := by
  exact complete 1 0 block7 time7 0 rfl

def raw8 (i x : Nat) : Bool := ([[], [], []][i]?.getD [])[x]?.getD false
def block8 (i : Nat) : Nat := [0, 0][i]?.getD 0
def order8 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def time8 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
theorem input_8 : ContextOK 0 0 2 raw8 block8 order8 time8 := by
  exact capture 0 0 2 raw8 block8 order8 time8 rfl rfl
theorem report_8 : Review 0 0 2 raw8 block8 time8 2 2 false := by
  exact totals input_8 2 2 false rfl rfl rfl
def pick8_0 (i : Nat) : Nat := [0][i]?.getD 0
def group8_0 (i : Nat) : Bool := [false, true, false][i]?.getD false
def probe8_0 (i : Nat) : Nat := [2, 0, 1][i]?.getD 0
theorem whole_8_0 : Page 1 2 block8 AllRows 0 group8_0 := by
  exact address 1 2 block8 AllRows pick8_0 group8_0 0 rfl rfl
theorem part_8_0 : Page 1 2 block8 (Late time8) 0 group8_0 := by
  exact address 1 2 block8 (Late time8) pick8_0 group8_0 0 rfl rfl
theorem dispute_8_0 : Dispute 0 0 2 raw8 block8 time8 group8_0 probe8_0 := by
  exact challenge input_8 whole_8_0 part_8_0 probe8_0 rfl
def pick8_1 (i : Nat) : Nat := [1][i]?.getD 0
def group8_1 (i : Nat) : Bool := [false, false, true][i]?.getD false
def probe8_1 (i : Nat) : Nat := [1, 0, 2][i]?.getD 0
theorem whole_8_1 : Page 1 2 block8 AllRows 1 group8_1 := by
  exact address 1 2 block8 AllRows pick8_1 group8_1 1 rfl rfl
theorem part_8_1 : Page 1 2 block8 (Late time8) 1 group8_1 := by
  exact address 1 2 block8 (Late time8) pick8_1 group8_1 1 rfl rfl
theorem dispute_8_1 : Dispute 0 0 2 raw8 block8 time8 group8_1 probe8_1 := by
  exact challenge input_8 whole_8_1 part_8_1 probe8_1 rfl

def raw9 (i x : Nat) : Bool := ([[false, false], [true, true], [true, true], [true, true]][i]?.getD [])[x]?.getD false
def block9 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
def order9 (i : Nat) : Nat := [2, 3, 1, 0][i]?.getD 0
def time9 (i : Nat) : Nat := [3, 2, 0, 1][i]?.getD 0
theorem input_9 : ContextOK 2 0 3 raw9 block9 order9 time9 := by
  exact capture 2 0 3 raw9 block9 order9 time9 rfl rfl
theorem report_9 : Review 2 0 3 raw9 block9 time9 3 0 true := by
  exact totals input_9 3 0 true rfl rfl rfl
theorem clear_9 : 0 < 1 ∧ ∀i,i<3 → block9 i=0 → time9 (i+1)<time9 0 := by
  exact complete 1 3 block9 time9 0 rfl

def raw10 (i x : Nat) : Bool := ([[false, false], [false, false]][i]?.getD [])[x]?.getD false
def block10 (i : Nat) : Nat := [0][i]?.getD 0
def order10 (i : Nat) : Nat := [0, 1][i]?.getD 0
def time10 (i : Nat) : Nat := [0, 1][i]?.getD 0
theorem input_10 : ContextOK 2 3 1 raw10 block10 order10 time10 := by
  exact capture 2 3 1 raw10 block10 order10 time10 rfl rfl
theorem report_10 : Review 2 3 1 raw10 block10 time10 1 1 false := by
  exact totals input_10 1 1 false rfl rfl rfl
def pick10_0 (i : Nat) : Nat := [0][i]?.getD 0
def group10_0 (i : Nat) : Bool := [false, true][i]?.getD false
def probe10_0 (i : Nat) : Nat := [0, 1][i]?.getD 0
theorem whole_10_0 : Page 1 1 block10 AllRows 0 group10_0 := by
  exact address 1 1 block10 AllRows pick10_0 group10_0 0 rfl rfl
theorem part_10_0 : Page 1 1 block10 (Late time10) 0 group10_0 := by
  exact address 1 1 block10 (Late time10) pick10_0 group10_0 0 rfl rfl
theorem dispute_10_0 : Dispute 2 3 1 raw10 block10 time10 group10_0 probe10_0 := by
  exact challenge input_10 whole_10_0 part_10_0 probe10_0 rfl

def raw11 (i x : Nat) : Bool := ([[false, false, false, false], [false, false, true, true], [true, false, false, true], [false, true, false, true], [true, true, false, false], [false, true, true, false], [true, false, true, false]][i]?.getD [])[x]?.getD false
def block11 (i : Nat) : Nat := [0, 2, 1, 5, 3, 4][i]?.getD 0
def order11 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6][i]?.getD 0
def time11 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6][i]?.getD 0
theorem input_11 : ContextOK 4 2 6 raw11 block11 order11 time11 := by
  exact capture 4 2 6 raw11 block11 order11 time11 rfl rfl
theorem report_11 : Review 4 2 6 raw11 block11 time11 1 1 false := by
  exact totals input_11 1 1 false rfl rfl rfl
def pick11_0 (i : Nat) : Nat := [0, 2, 1, 4, 5, 3][i]?.getD 0
def group11_0 (i : Nat) : Bool := [false, true, true, true, true, true, true][i]?.getD false
def probe11_0 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5, 6][i]?.getD 0
theorem whole_11_0 : Page 6 6 block11 AllRows 0 group11_0 := by
  exact address 6 6 block11 AllRows pick11_0 group11_0 0 rfl rfl
theorem part_11_0 : Page 6 6 block11 (Late time11) 0 group11_0 := by
  exact address 6 6 block11 (Late time11) pick11_0 group11_0 0 rfl rfl
theorem dispute_11_0 : Dispute 4 2 6 raw11 block11 time11 group11_0 probe11_0 := by
  exact challenge input_11 whole_11_0 part_11_0 probe11_0 rfl

def raw12 (i x : Nat) : Bool := ([[false, false, false, false, false], [true, true, true, false, false], [false, true, true, true, false]][i]?.getD [])[x]?.getD false
def block12 (i : Nat) : Nat := [9, 6][i]?.getD 0
def order12 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def time12 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
theorem input_12 : ContextOK 5 2 2 raw12 block12 order12 time12 := by
  exact capture 5 2 2 raw12 block12 order12 time12 rfl rfl
theorem report_12 : Review 5 2 2 raw12 block12 time12 0 0 true := by
  exact totals input_12 0 0 true rfl rfl rfl
theorem clear_12 : 0 < 10 ∧ ∀i,i<2 → block12 i=0 → time12 (i+1)<time12 0 := by
  exact complete 10 2 block12 time12 0 rfl
