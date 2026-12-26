import MissingFactors
open RunNames LineItems EveryQuote DecisionTime OmissionClock MissingFactors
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

def strict (m : Nat) (r : View) :=
  allTests m (fun i => decide (r i<m) &&
    allTests m (fun j => !(sameN (r i) (r j)) || sameN i j))
def served (t k m : Nat) (d : Menu) (f : Mark) :=
  allTests m (fun i => allTests (Ways t k) (fun b =>
    oneTest m (fun j => f j && Reads t d j (Trim t k d i b))))
private theorem is_order {m : Nat} {r : View} (ok : strict m r=true) : Order m r := by
  have both' := (allTests_iff _ _).mp ok
  constructor
  · intro i hi
    exact show r i<m from of_decide_eq_true ((Bool.and_eq_true _ _).mp (both' i hi)).1
  · intro i j hi hj e
    have v := (allTests_iff _ _).mp ((Bool.and_eq_true _ _).mp (both' i hi)).2 j hj
    change r i=r j at e
    simpa [sameN,e,eqN] using v

private theorem coverage {t k m : Nat} {d : Menu} {f : Mark}
    (ok : served t k m d f=true) : Covers t k m d f := by
  rintro a lim ⟨i,hi,matchA⟩
  obtain ⟨b,hb,u⟩ := spread_law t k a lim
  have h := (allTests_iff _ _).mp ((allTests_iff _ _).mp ok i hi) b hb
  obtain ⟨j,hj,both'⟩ := oneTest_sound _ _ h
  obtain ⟨on,yes⟩ := (Bool.and_eq_true _ _).mp both'
  exact ⟨j,hj,on,fun x hx lit' => (read_law _ _ _ _).mp yes x hx
    ((Bool.and_eq_true _ _).mpr ⟨u _ hx lit',matchA _ hx lit'⟩)⟩

def arranged (raw : Menu) (f : View) : Menu := fun j => raw (f j)
def thresholds (t k b n : Nat) (d : Menu) (h : View) :=
  allTests n fun i =>
    Lock t k (b+n) d (Remaining b) (b+i) &&
    (sameN (h i) (Rise t k b n d i) &&
      allTests n (fun j => decide (j≤i) || decide (h j≤h i)))
def Inventory (t k b n : Nat) (raw : Menu) (f h : View) (total : Nat) :=
  let d := arranged raw f
  Order (b+n) f ∧ FinalOnly t k (b+n) d (Remaining b) ∧ Release t k b n d h ∧
  Sorted b n h ∧ Count b n h=total ∧ Enumerates b n h ∧
  (∀r,History t k b n d r ↔ Allowed b n h r)

theorem inventory (t k b n : Nat) (raw : Menu) (f h : View) (total : Nat)
    (a : strict (b+n) f=true) (u : served t k (b+n) (arranged raw f) (Remaining b)=true)
    (v : thresholds t k b n (arranged raw f) h=true) (e : Count b n h=total) :
    Inventory t k b n raw f h total := by
  let d := arranged raw f
  have atRow := (allTests_iff _ _).mp v
  have stable : FinalOnly t k (b+n) d (Remaining b) := by
    refine ⟨coverage u,?_⟩
    intro i hi on
    have ge : b≤i := by simpa [eqB,lit,Remaining,notB,ltBit] using on
    change i<b+n at hi
    have x := ((Bool.and_eq_true _ _).mp (atRow (i-b) (by omega))).1
    rw [Nat.add_sub_of_le ge] at x
    exact (lock_law _ _ _ _ _ _).mp x
  have rel : Release t k b n d h := by
    intro i hi
    have x := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (atRow i hi)).2).1
    have y : h i=Rise t k b n d i := of_decide_eq_true x
    rw [y]
    exact rise_law _ _ _ _ _ stable i hi
  have s : Sorted b n h := by
    refine ⟨fun i hi => (rel _ hi).1,?_⟩
    intro i j ij jn
    have x := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      (atRow i (Nat.lt_trans ij jn))).2).2
    have y := (allTests_iff _ _).mp x j jn
    have lt : i<j := ij
    simpa [Nat.not_le.mpr lt,leN] using y
  exact ⟨is_order a,stable,rel,s,e,count_law _ _ _ s,
    fun r => history_law t k b n d h r stable.1 rel⟩

def Impossible (t k b n : Nat) (raw : Menu) (f : View) :=
  Order (b+n) f ∧ ∀r,¬History t k b n (arranged raw f) r

private theorem final_check {t k b n : Nat} {d : Menu} {r : View}
    (h : History t k b n d r) : FinalOnly t k (b+n) d (Remaining b) :=
  (reach_law _ _ _ _ _).mpr ⟨r,h.1,h.2.2⟩

theorem redundant (t k b n : Nat) (raw : Menu) (f : View) (i : Nat)
    (ord : strict (b+n) f=true) (hi : i<b+n) (held : b≤i)
    (u : Lock t k (b+n) (arranged raw f) (Remaining b) i=false) :
    Impossible t k b n raw f := by
  refine ⟨is_order ord,?_⟩
  intro r h
  have p := (final_check h).2 i hi (by simp [eqB,lit,Remaining,notB,ltBit,held])
  exact Bool.noConfusion (Eq.trans u.symm ((lock_law _ _ _ _ _ _).mpr p))

def emptyTest (t b n : Nat) (d : Menu) (a : Mark) :=
  allTests (b+n) fun i => !(Remaining b i && Reads t d i a)

theorem missing (t k b n : Nat) (raw : Menu) (f : View) (a : Mark) (i : Nat)
    (ord : strict (b+n) f=true) (hi : i<b+n) (small : size t a≤k)
    (yes : Reads t (arranged raw f) i a=true)
    (no : emptyTest t b n (arranged raw f) a=true) : Impossible t k b n raw f := by
  refine ⟨is_order ord,?_⟩
  intro r h
  obtain ⟨j,hj,on,ok⟩ := (final_check h).1 a small ⟨i,hi,(read_law _ _ _ _).mp yes⟩
  have v : Remaining b j=true := on
  have u : Reads t (arranged raw f) j a=true := (read_law _ _ _ _).mpr ok
  have bad := (allTests_iff _ _).mp no j hj
  simp [v,u] at bad

def factorsOK (b n : Nat) (h u w : View) :=
  allTests b (fun q => sameN (u q) (Choices b n h q)) &&
  allTests n (fun i => sameN (w i) (Width b h i))
def Measured (t k b n : Nat) (raw : Menu) (f h : View) (total : Nat) (u w : View) :=
  Inventory t k b n raw f h total ∧
  Certified t k b n (arranged raw f) h ∧
  Agree b u (Mobile t k (b+n) (arranged raw f)) ∧
  Agree n w (Width b h) ∧ total*productTo u b=Factorial (b+n)

theorem measured (t k b n : Nat) (raw : Menu) (f h : View) (total : Nat) (u w : View)
    (a : strict (b+n) f=true) (v : served t k (b+n) (arranged raw f) (Remaining b)=true)
    (z : thresholds t k b n (arranged raw f) h=true) (e : Count b n h=total)
    (ok : factorsOK b n h u w=true) : Measured t k b n raw f h total u w := by
  have inv := inventory t k b n raw f h total a v z e
  have cert : Certified t k b n (arranged raw f) h := ⟨inv.2.1.1,inv.2.2.1,inv.2.2.2.1⟩
  obtain ⟨x,y⟩ := (Bool.and_eq_true _ _).mp ok
  have data : ∀i,i<b → u i=Choices b n h i :=
    fun i l => of_decide_eq_true ((allTests_iff _ _).mp x i l)
  refine ⟨inv,cert,?_,?_,?_⟩
  · intro i hi
    exact Eq.trans (data i hi) (Eq.symm (available_law _ _ _ _ _ _ i cert (Nat.le_of_lt hi)))
  · intro i hi
    exact show w i=Width b h i from of_decide_eq_true ((allTests_iff _ _).mp y i hi)
  · have prod : ∀j,j≤b → productTo u j=productTo (Choices b n h) j := by
      intro j
      induction j with
      | zero => intro _;rfl
      | succ j ih =>
        intro l
        rw [productTo,productTo,ih (by omega),data j l]
    rw [← e,prod b (Nat.le_refl _)]
    exact product_law b n h cert.2.2

def Edge (b n p : Nat) (raw : Menu) (f g v x y : View) :=
  Adjacent b n p (arranged raw f) (arranged raw g) v ∧
  (∀q,q<b → q≠p+1 → x q=y q) ∧
  (∀i,i<b+n → g i=f (v i))

theorem edge {t k b n : Nat} {raw : Menu} {f g h l x y w z : View} {u r : Nat}
    (a : Measured t k b n raw f h u x w) (c : Measured t k b n raw g l r y z)
    (p : Nat) (v : View) (small : p+1<b) (o : strict (b+n) v=true)
    (seq : allTests b (fun i => sameN (v i) (Interchange p i))=true)
    (map : allTests (b+n) (fun i => sameN (g i) (f (v i)))=true) :
    Edge b n p raw f g v x y ∧ u*x (p+1)=r*y (p+1) := by
  have names : ∀i,i<b+n → g i=f (v i) :=
    fun i hi => of_decide_eq_true ((allTests_iff _ _).mp map i hi)
  have adj : Adjacent b n p (arranged raw f) (arranged raw g) v := by
    refine ⟨small,is_order o,?_,?_⟩
    · intro i hi
      exact show v i=Interchange p i from of_decide_eq_true ((allTests_iff _ _).mp seq i hi)
    · intro i hi j
      unfold arranged
      rw [names i hi];rfl
  refine ⟨⟨adj,?_,names⟩,?_⟩
  · intro i hi diff
    exact Eq.trans (a.2.2.1 i hi) (Eq.trans
      (local_law _ _ _ _ _ _ _ _ _ adj (Nat.le_of_lt hi) diff) (Eq.symm (c.2.2.1 i hi)))
  · have ux : Count b n h=u := a.1.2.2.2.2.1
    have ry : Count b n l=r := c.1.2.2.2.2.1
    rw [← ux,← ry,a.2.2.1 _ small,c.2.2.1 _ small]
    exact swap_law _ _ _ _ _ _ _ _ _ _ adj a.2.1 c.2.1


def RemovableRows (t k b n : Nat) (raw : Menu) (f : View) (members : Menu) :=
  Order (b+n) f ∧ ∀q,q<b → ∀i,i<b+n →
    members q (f i)=Free t k (b+n) (arranged raw f) (Remaining q) i

def membershipOK (t k b n : Nat) (raw : Menu) (f : View) (members : Menu) :=
  allTests b (fun q => allTests (b+n) (fun i =>
    members q (f i) == Free t k (b+n) (arranged raw f) (Remaining q) i))

theorem membership (t k b n : Nat) (raw : Menu) (f : View) (members : Menu)
    (o : strict (b+n) f=true) (h : membershipOK t k b n raw f members=true) :
    RemovableRows t k b n raw f members := by
  refine ⟨is_order o,?_⟩
  intro q hq i hi
  exact eq_of_beq ((allTests_iff _ _).mp ((allTests_iff _ _).mp h q hq) i hi)

def raw0 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def label0_0 (i : Nat) : Nat := [3, 4, 0, 1, 2][i]?.getD 0
def wait0_0 (i : Nat) : Nat := [2, 1, 0][i]?.getD 0
def free0_0 (i : Nat) : Nat := [4, 2][i]?.getD 0
def slots0_0 (i : Nat) : Nat := [1, 3, 5][i]?.getD 0
theorem report_0_0 : Measured 4 1 2 3 raw0 label0_0 wait0_0 15 free0_0 slots0_0 := by
  exact measured 4 1 2 3 raw0 label0_0 wait0_0 15 free0_0 slots0_0 rfl rfl rfl rfl rfl
def marks0_0 (i x : Nat) : Bool := ([[true, true, false, true, true], [true, false, false, false, true]][i]?.getD [])[x]?.getD false
theorem rows_0_0 : RemovableRows 4 1 2 3 raw0 label0_0 marks0_0 := by
  exact membership 4 1 2 3 raw0 label0_0 marks0_0 rfl rfl
def label0_1 (i : Nat) : Nat := [4, 3, 0, 1, 2][i]?.getD 0
def wait0_1 (i : Nat) : Nat := [2, 2, 0][i]?.getD 0
def free0_1 (i : Nat) : Nat := [4, 3][i]?.getD 0
def slots0_1 (i : Nat) : Nat := [1, 2, 5][i]?.getD 0
theorem report_0_1 : Measured 4 1 2 3 raw0 label0_1 wait0_1 10 free0_1 slots0_1 := by
  exact measured 4 1 2 3 raw0 label0_1 wait0_1 10 free0_1 slots0_1 rfl rfl rfl rfl rfl
def marks0_1 (i x : Nat) : Bool := ([[true, true, false, true, true], [true, true, false, true, false]][i]?.getD [])[x]?.getD false
theorem rows_0_1 : RemovableRows 4 1 2 3 raw0 label0_1 marks0_1 := by
  exact membership 4 1 2 3 raw0 label0_1 marks0_1 rfl rfl
def link0 (i : Nat) : Nat := [1, 0, 2, 3, 4][i]?.getD 0
theorem pair_0 : Edge 2 3 0 raw0 label0_0 label0_1 link0 free0_0 free0_1 ∧ 15 * free0_0 1 = 10 * free0_1 1 := by
  exact edge report_0_0 report_0_1 0 link0 (by decide) rfl rfl rfl

def raw1 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def label1_0 (i : Nat) : Nat := [0, 1, 4, 3, 2][i]?.getD 0
def wait1_0 (i : Nat) : Nat := [2, 0][i]?.getD 0
def free1_0 (i : Nat) : Nat := [4, 3, 1][i]?.getD 0
def slots1_0 (i : Nat) : Nat := [2, 5][i]?.getD 0
theorem report_1_0 : Measured 4 1 3 2 raw1 label1_0 wait1_0 10 free1_0 slots1_0 := by
  exact measured 4 1 3 2 raw1 label1_0 wait1_0 10 free1_0 slots1_0 rfl rfl rfl rfl rfl
def marks1_0 (i x : Nat) : Bool := ([[true, true, false, true, true], [false, true, false, true, true], [false, false, false, false, true]][i]?.getD [])[x]?.getD false
theorem rows_1_0 : RemovableRows 4 1 3 2 raw1 label1_0 marks1_0 := by
  exact membership 4 1 3 2 raw1 label1_0 marks1_0 rfl rfl
def label1_1 (i : Nat) : Nat := [0, 4, 1, 3, 2][i]?.getD 0
def wait1_1 (i : Nat) : Nat := [2, 0][i]?.getD 0
def free1_1 (i : Nat) : Nat := [4, 3, 1][i]?.getD 0
def slots1_1 (i : Nat) : Nat := [2, 5][i]?.getD 0
theorem report_1_1 : Measured 4 1 3 2 raw1 label1_1 wait1_1 10 free1_1 slots1_1 := by
  exact measured 4 1 3 2 raw1 label1_1 wait1_1 10 free1_1 slots1_1 rfl rfl rfl rfl rfl
def marks1_1 (i x : Nat) : Bool := ([[true, true, false, true, true], [false, true, false, true, true], [false, true, false, false, false]][i]?.getD [])[x]?.getD false
theorem rows_1_1 : RemovableRows 4 1 3 2 raw1 label1_1 marks1_1 := by
  exact membership 4 1 3 2 raw1 label1_1 marks1_1 rfl rfl
def link1 (i : Nat) : Nat := [0, 2, 1, 3, 4][i]?.getD 0
theorem pair_1 : Edge 3 2 1 raw1 label1_0 label1_1 link1 free1_0 free1_1 ∧ 10 * free1_0 2 = 10 * free1_1 2 := by
  exact edge report_1_0 report_1_1 1 link1 (by decide) rfl rfl rfl

def raw2 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def label2_0 (i : Nat) : Nat := [3, 4, 0, 1, 2][i]?.getD 0
def test2_0 (i : Nat) : Bool := [true, true, false, false][i]?.getD false
theorem report_2_0 : Impossible 4 2 2 3 raw2 label2_0 := by
  exact missing 4 2 2 3 raw2 label2_0 test2_0 0 rfl (by decide) (by decide) rfl rfl
def label2_1 (i : Nat) : Nat := [4, 3, 0, 1, 2][i]?.getD 0
def test2_1 (i : Nat) : Bool := [true, true, false, false][i]?.getD false
theorem report_2_1 : Impossible 4 2 2 3 raw2 label2_1 := by
  exact missing 4 2 2 3 raw2 label2_1 test2_1 1 rfl (by decide) (by decide) rfl rfl

def raw3 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true]][i]?.getD [])[x]?.getD false
def label3_0 (i : Nat) : Nat := [0, 1, 3, 2][i]?.getD 0
def wait3_0 (i : Nat) : Nat := [1, 0][i]?.getD 0
def free3_0 (i : Nat) : Nat := [3, 1][i]?.getD 0
def slots3_0 (i : Nat) : Nat := [2, 4][i]?.getD 0
theorem report_3_0 : Measured 4 1 2 2 raw3 label3_0 wait3_0 8 free3_0 slots3_0 := by
  exact measured 4 1 2 2 raw3 label3_0 wait3_0 8 free3_0 slots3_0 rfl rfl rfl rfl rfl
def marks3_0 (i x : Nat) : Bool := ([[true, true, false, true], [false, true, false, false]][i]?.getD [])[x]?.getD false
theorem rows_3_0 : RemovableRows 4 1 2 2 raw3 label3_0 marks3_0 := by
  exact membership 4 1 2 2 raw3 label3_0 marks3_0 rfl rfl
def label3_1 (i : Nat) : Nat := [1, 0, 3, 2][i]?.getD 0
def wait3_1 (i : Nat) : Nat := [1, 0][i]?.getD 0
def free3_1 (i : Nat) : Nat := [3, 1][i]?.getD 0
def slots3_1 (i : Nat) : Nat := [2, 4][i]?.getD 0
theorem report_3_1 : Measured 4 1 2 2 raw3 label3_1 wait3_1 8 free3_1 slots3_1 := by
  exact measured 4 1 2 2 raw3 label3_1 wait3_1 8 free3_1 slots3_1 rfl rfl rfl rfl rfl
def marks3_1 (i x : Nat) : Bool := ([[true, true, false, true], [true, false, false, false]][i]?.getD [])[x]?.getD false
theorem rows_3_1 : RemovableRows 4 1 2 2 raw3 label3_1 marks3_1 := by
  exact membership 4 1 2 2 raw3 label3_1 marks3_1 rfl rfl
def link3 (i : Nat) : Nat := [1, 0, 2, 3][i]?.getD 0
theorem pair_3 : Edge 2 2 0 raw3 label3_0 label3_1 link3 free3_0 free3_1 ∧ 8 * free3_0 1 = 8 * free3_1 1 := by
  exact edge report_3_0 report_3_1 0 link3 (by decide) rfl rfl rfl

def raw4 (i x : Nat) : Bool := ([[false, false, false], [true, true, true], [false, true, true], [true, false, true], [true, true, false]][i]?.getD [])[x]?.getD false
def label4_0 (i : Nat) : Nat := [0, 1, 2, 3, 4][i]?.getD 0
def wait4_0 (i : Nat) : Nat := [1, 1, 1][i]?.getD 0
def free4_0 (i : Nat) : Nat := [5, 1][i]?.getD 0
def slots4_0 (i : Nat) : Nat := [2, 3, 4][i]?.getD 0
theorem report_4_0 : Measured 3 1 2 3 raw4 label4_0 wait4_0 24 free4_0 slots4_0 := by
  exact measured 3 1 2 3 raw4 label4_0 wait4_0 24 free4_0 slots4_0 rfl rfl rfl rfl rfl
def marks4_0 (i x : Nat) : Bool := ([[true, true, true, true, true], [false, true, false, false, false]][i]?.getD [])[x]?.getD false
theorem rows_4_0 : RemovableRows 3 1 2 3 raw4 label4_0 marks4_0 := by
  exact membership 3 1 2 3 raw4 label4_0 marks4_0 rfl rfl
def label4_1 (i : Nat) : Nat := [1, 0, 2, 3, 4][i]?.getD 0
def wait4_1 (i : Nat) : Nat := [2, 2, 2][i]?.getD 0
def free4_1 (i : Nat) : Nat := [5, 4][i]?.getD 0
def slots4_1 (i : Nat) : Nat := [1, 2, 3][i]?.getD 0
theorem report_4_1 : Measured 3 1 2 3 raw4 label4_1 wait4_1 6 free4_1 slots4_1 := by
  exact measured 3 1 2 3 raw4 label4_1 wait4_1 6 free4_1 slots4_1 rfl rfl rfl rfl rfl
def marks4_1 (i x : Nat) : Bool := ([[true, true, true, true, true], [true, false, true, true, true]][i]?.getD [])[x]?.getD false
theorem rows_4_1 : RemovableRows 3 1 2 3 raw4 label4_1 marks4_1 := by
  exact membership 3 1 2 3 raw4 label4_1 marks4_1 rfl rfl
def link4 (i : Nat) : Nat := [1, 0, 2, 3, 4][i]?.getD 0
theorem pair_4 : Edge 2 3 0 raw4 label4_0 label4_1 link4 free4_0 free4_1 ∧ 24 * free4_0 1 = 6 * free4_1 1 := by
  exact edge report_4_0 report_4_1 0 link4 (by decide) rfl rfl rfl

def raw5 (i x : Nat) : Bool := ([[false, false, false], [true, true, true], [false, true, true], [true, false, true], [true, true, false]][i]?.getD [])[x]?.getD false
def label5_0 (i : Nat) : Nat := [1, 0, 2, 3, 4][i]?.getD 0
def wait5_0 (i : Nat) : Nat := [2, 2, 2][i]?.getD 0
def free5_0 (i : Nat) : Nat := [5, 4][i]?.getD 0
def slots5_0 (i : Nat) : Nat := [1, 2, 3][i]?.getD 0
theorem report_5_0 : Measured 3 1 2 3 raw5 label5_0 wait5_0 6 free5_0 slots5_0 := by
  exact measured 3 1 2 3 raw5 label5_0 wait5_0 6 free5_0 slots5_0 rfl rfl rfl rfl rfl
def marks5_0 (i x : Nat) : Bool := ([[true, true, true, true, true], [true, false, true, true, true]][i]?.getD [])[x]?.getD false
theorem rows_5_0 : RemovableRows 3 1 2 3 raw5 label5_0 marks5_0 := by
  exact membership 3 1 2 3 raw5 label5_0 marks5_0 rfl rfl
def label5_1 (i : Nat) : Nat := [0, 1, 2, 3, 4][i]?.getD 0
def wait5_1 (i : Nat) : Nat := [1, 1, 1][i]?.getD 0
def free5_1 (i : Nat) : Nat := [5, 1][i]?.getD 0
def slots5_1 (i : Nat) : Nat := [2, 3, 4][i]?.getD 0
theorem report_5_1 : Measured 3 1 2 3 raw5 label5_1 wait5_1 24 free5_1 slots5_1 := by
  exact measured 3 1 2 3 raw5 label5_1 wait5_1 24 free5_1 slots5_1 rfl rfl rfl rfl rfl
def marks5_1 (i x : Nat) : Bool := ([[true, true, true, true, true], [false, true, false, false, false]][i]?.getD [])[x]?.getD false
theorem rows_5_1 : RemovableRows 3 1 2 3 raw5 label5_1 marks5_1 := by
  exact membership 3 1 2 3 raw5 label5_1 marks5_1 rfl rfl
def link5 (i : Nat) : Nat := [1, 0, 2, 3, 4][i]?.getD 0
theorem pair_5 : Edge 2 3 0 raw5 label5_0 label5_1 link5 free5_0 free5_1 ∧ 6 * free5_0 1 = 24 * free5_1 1 := by
  exact edge report_5_0 report_5_1 0 link5 (by decide) rfl rfl rfl

def raw6 (i x : Nat) : Bool := ([[false, true], [true, false], [false, false], [false, true], [true, false]][i]?.getD [])[x]?.getD false
def label6_0 (i : Nat) : Nat := [0, 1, 2, 3, 4][i]?.getD 0
def wait6_0 (i : Nat) : Nat := [3, 3][i]?.getD 0
def free6_0 (i : Nat) : Nat := [5, 4, 3][i]?.getD 0
def slots6_0 (i : Nat) : Nat := [1, 2][i]?.getD 0
theorem report_6_0 : Measured 2 1 3 2 raw6 label6_0 wait6_0 2 free6_0 slots6_0 := by
  exact measured 2 1 3 2 raw6 label6_0 wait6_0 2 free6_0 slots6_0 rfl rfl rfl rfl rfl
def marks6_0 (i x : Nat) : Bool := ([[true, true, true, true, true], [false, true, true, true, true], [false, false, true, true, true]][i]?.getD [])[x]?.getD false
theorem rows_6_0 : RemovableRows 2 1 3 2 raw6 label6_0 marks6_0 := by
  exact membership 2 1 3 2 raw6 label6_0 marks6_0 rfl rfl
def label6_1 (i : Nat) : Nat := [1, 0, 2, 3, 4][i]?.getD 0
def wait6_1 (i : Nat) : Nat := [3, 3][i]?.getD 0
def free6_1 (i : Nat) : Nat := [5, 4, 3][i]?.getD 0
def slots6_1 (i : Nat) : Nat := [1, 2][i]?.getD 0
theorem report_6_1 : Measured 2 1 3 2 raw6 label6_1 wait6_1 2 free6_1 slots6_1 := by
  exact measured 2 1 3 2 raw6 label6_1 wait6_1 2 free6_1 slots6_1 rfl rfl rfl rfl rfl
def marks6_1 (i x : Nat) : Bool := ([[true, true, true, true, true], [true, false, true, true, true], [false, false, true, true, true]][i]?.getD [])[x]?.getD false
theorem rows_6_1 : RemovableRows 2 1 3 2 raw6 label6_1 marks6_1 := by
  exact membership 2 1 3 2 raw6 label6_1 marks6_1 rfl rfl
def link6 (i : Nat) : Nat := [1, 0, 2, 3, 4][i]?.getD 0
theorem pair_6 : Edge 3 2 0 raw6 label6_0 label6_1 link6 free6_0 free6_1 ∧ 2 * free6_0 1 = 2 * free6_1 1 := by
  exact edge report_6_0 report_6_1 0 link6 (by decide) rfl rfl rfl

def raw7 (i x : Nat) : Bool := ([[], [], []][i]?.getD [])[x]?.getD false
def label7_0 (i : Nat) : Nat := [1, 0, 2][i]?.getD 0
def wait7_0 (i : Nat) : Nat := [2][i]?.getD 0
def free7_0 (i : Nat) : Nat := [3, 2][i]?.getD 0
def slots7_0 (i : Nat) : Nat := [1][i]?.getD 0
theorem report_7_0 : Measured 0 0 2 1 raw7 label7_0 wait7_0 1 free7_0 slots7_0 := by
  exact measured 0 0 2 1 raw7 label7_0 wait7_0 1 free7_0 slots7_0 rfl rfl rfl rfl rfl
def marks7_0 (i x : Nat) : Bool := ([[true, true, true], [true, false, true]][i]?.getD [])[x]?.getD false
theorem rows_7_0 : RemovableRows 0 0 2 1 raw7 label7_0 marks7_0 := by
  exact membership 0 0 2 1 raw7 label7_0 marks7_0 rfl rfl
def label7_1 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def wait7_1 (i : Nat) : Nat := [2][i]?.getD 0
def free7_1 (i : Nat) : Nat := [3, 2][i]?.getD 0
def slots7_1 (i : Nat) : Nat := [1][i]?.getD 0
theorem report_7_1 : Measured 0 0 2 1 raw7 label7_1 wait7_1 1 free7_1 slots7_1 := by
  exact measured 0 0 2 1 raw7 label7_1 wait7_1 1 free7_1 slots7_1 rfl rfl rfl rfl rfl
def marks7_1 (i x : Nat) : Bool := ([[true, true, true], [false, true, true]][i]?.getD [])[x]?.getD false
theorem rows_7_1 : RemovableRows 0 0 2 1 raw7 label7_1 marks7_1 := by
  exact membership 0 0 2 1 raw7 label7_1 marks7_1 rfl rfl
def link7 (i : Nat) : Nat := [1, 0, 2][i]?.getD 0
theorem pair_7 : Edge 2 1 0 raw7 label7_0 label7_1 link7 free7_0 free7_1 ∧ 1 * free7_0 1 = 1 * free7_1 1 := by
  exact edge report_7_0 report_7_1 0 link7 (by decide) rfl rfl rfl

def raw8 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
def label8_0 (i : Nat) : Nat := [][i]?.getD 0
def wait8_0 (i : Nat) : Nat := [][i]?.getD 0
def free8_0 (i : Nat) : Nat := [][i]?.getD 0
def slots8_0 (i : Nat) : Nat := [][i]?.getD 0
theorem report_8_0 : Measured 0 0 0 0 raw8 label8_0 wait8_0 1 free8_0 slots8_0 := by
  exact measured 0 0 0 0 raw8 label8_0 wait8_0 1 free8_0 slots8_0 rfl rfl rfl rfl rfl
def marks8_0 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem rows_8_0 : RemovableRows 0 0 0 0 raw8 label8_0 marks8_0 := by
  exact membership 0 0 0 0 raw8 label8_0 marks8_0 rfl rfl

def raw9 (i x : Nat) : Bool := ([[false], [true]][i]?.getD [])[x]?.getD false
def label9_0 (i : Nat) : Nat := [0, 1][i]?.getD 0
theorem report_9_0 : Impossible 1 1 0 2 raw9 label9_0 := by
  exact redundant 1 1 0 2 raw9 label9_0 1 rfl (by decide) (by decide) rfl

def raw10 (i x : Nat) : Bool := ([[false, false, true, true], [false, true, false, true], [false, true, true, false], [true, false, false, true], [true, false, true, false], [true, true, false, false]][i]?.getD [])[x]?.getD false
def label10_0 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5][i]?.getD 0
def wait10_0 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0][i]?.getD 0
def free10_0 (i : Nat) : Nat := [][i]?.getD 0
def slots10_0 (i : Nat) : Nat := [1, 2, 3, 4, 5, 6][i]?.getD 0
theorem report_10_0 : Measured 4 2 0 6 raw10 label10_0 wait10_0 720 free10_0 slots10_0 := by
  exact measured 4 2 0 6 raw10 label10_0 wait10_0 720 free10_0 slots10_0 rfl rfl rfl rfl rfl
def marks10_0 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem rows_10_0 : RemovableRows 4 2 0 6 raw10 label10_0 marks10_0 := by
  exact membership 4 2 0 6 raw10 label10_0 marks10_0 rfl rfl
