import AllPairs
open RunNames LineItems EveryQuote DecisionTime AllPairs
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

def served (t k m : Nat) (d : Menu) (f : Mark) :=
  allTests m (fun i => allTests (Ways t k) (fun b =>
    oneTest m (fun j => f j && Reads t d j (Trim t k d i b))))
private theorem coverage {t k m : Nat} {d : Menu} {f : Mark}
    (ok : served t k m d f=true) : Covers t k m d f := by
  rintro a lim ⟨i,hi,matchA⟩
  obtain ⟨b,hb,u⟩ := spread_law t k a lim
  have h := (allTests_iff _ _).mp ((allTests_iff _ _).mp ok i hi) b hb
  obtain ⟨j,hj,both'⟩ := oneTest_sound _ _ h
  obtain ⟨on,yes⟩ := (Bool.and_eq_true _ _).mp both'
  exact ⟨j,hj,on,fun x hx lit' => (read_law _ _ _ _).mp yes x hx
    ((Bool.and_eq_true _ _).mpr ⟨u _ hx lit',matchA _ hx lit'⟩)⟩

def sound (t k m : Nat) (d : Menu) (f : Mark) :=
  served t k m d f && allTests m (fun i => !f i || Lock t k m d f i)
def graph (t k m : Nat) (d : Menu) (f : Mark) (x : Menu) :=
  allTests m (fun i => allTests m (fun j => x i j == Need t k m d f i j))
def enough (t k m : Nat) (d : Menu) (f : Mark) :=
  allTests m (fun i => !f i || Ready t k m d f i)

def Report (t k m : Nat) (d : Menu) (f : Mark) (x : Menu) (good : Bool) :=
  FinalOnly t k m d f ∧
  (∀i j,i<m → j<m → (x i j=true ↔ Must t k m d f i j)) ∧
  (good=true ↔ TrustPairs t k m d f)

theorem report (t k m : Nat) (d : Menu) (f : Mark) (x : Menu) (good : Bool)
    (reach : sound t k m d f=true) (table : graph t k m d f x=true)
    (value : enough t k m d f=good) : Report t k m d f x good := by
  have final : FinalOnly t k m d f := by
    obtain ⟨ok,all⟩ := (Bool.and_eq_true _ _).mp reach
    refine ⟨coverage ok,?_⟩
    intro i hi on
    have u := (allTests_iff _ _).mp all i hi
    change f i=true at on
    apply (lock_law _ _ _ _ _ _).mp
    simpa [on,eqB,lit] using u
  refine ⟨final,?_,?_⟩
  · intro i j hi hj
    have eq : x i j=Need t k m d f i j :=
      eq_of_beq ((allTests_iff _ _).mp ((allTests_iff _ _).mp table i hi) j hj)
    rw [eq];exact (forced_law t k m d f i j final hi hj).symm
  · rw [← value]
    unfold enough
    rw [allTests_iff]
    constructor
    · intro h
      apply (test_law _ _ _ _ _ final).mpr
      intro i hi on
      change f i=true at on
      simpa [on,eqB,lit] using h i hi
    · intro trust i hi
      cases e : f i with
      | false => rfl
      | true => exact (test_law _ _ _ _ _ final).mp trust i hi e

def Foil (t k m : Nat) (d : Menu) (f : Mark) (i : Nat) (r : View) :=
  let p := Probe m f i (Need t k m d f i)
  (∀ j,j<m → r j=p j) ∧ Order m p ∧ PassesPairs t k m d f p ∧ ¬Ends t k m d p f

theorem foil {t k m : Nat} {d : Menu} {f : Mark} {x : Menu}
    (r : Report t k m d f x false) (i : Nat) (p : View) (hi : i<m) (yes : f i=true)
    (no : Ready t k m d f i=false)
    (link : allTests m (fun j => sameN (p j) (Probe m f i (Need t k m d f i) j))=true) :
    Foil t k m d f i p := by
  refine ⟨?_,order_law m _,earliest_law _ _ _ _ _ _ r.1 hi,expose_law _ _ _ _ _ _ r.1 hi yes no⟩
  intro j hj
  exact of_decide_eq_true ((allTests_iff _ _).mp link j hj)

theorem no_sole (t k m : Nat) (d : Menu) (f : Mark) (i : Nat) (hi : i<m)
    (on : f i=true) (miss : Lock t k m d f i=false) : ¬FinalOnly t k m d f := by
  intro y
  exact Bool.noConfusion (Eq.trans miss.symm ((lock_law _ _ _ _ _ _).mpr (y.2 i hi on)))

theorem lost (t k m : Nat) (d : Menu) (f a : Mark) (i : Nat) (hi : i<m)
    (small : size t a≤k) (yes : Reads t d i a=true)
    (no : allTests m (fun j => !(f j && Reads t d j a))=true) : ¬FinalOnly t k m d f := by
  intro y
  obtain ⟨j,hj,on,v⟩ := y.1 a small ⟨i,hi,(read_law _ _ _ _).mp yes⟩
  have bad := (allTests_iff _ _).mp no j hj
  have hold : f j=true := on
  have pass : Reads t d j a=true := (read_law _ _ _ _).mpr v
  simp [hold,pass] at bad

def cube : Nat → (Mark → Bool) → Bool
  | 0, p => p (fun _ => false)
  | n+1, p => cube n (fun s => p (fun i => if i=n then false else s i) &&
      p (fun i => if i=n then true else s i))

private theorem cube_ok (n : Nat) (p : Mark → Bool) (all : cube n p=true) (s : Mark) :
    ∃u,(∀i,i<n → s i=u i) ∧ p u=true := by
  induction n generalizing p with
  | zero => exact ⟨fun _ => false,fun i hi => False.elim (Nat.not_lt_zero _ hi),all⟩
  | succ n ih =>
    rw [cube] at all
    obtain ⟨u,e,y⟩ := ih _ all
    refine ⟨fun i => if i=n then s n else u i,?_,?_⟩
    · intro i hi
      by_cases a : i=n
      · subst i;simp
      · simpa [a] using e i (by omega)
    · cases s n
      · exact ((Bool.and_eq_true _ _).mp y).1
      · exact ((Bool.and_eq_true _ _).mp y).2

def contained (m : Nat) (a s : Mark) :=
  allTests m (fun j => !a j || s j)
def active (m h : Nat) (b : Menu) (s : Mark) :=
  oneTest h (fun i => contained m (b i) s)

private theorem subset_ok {m : Nat} {a s : Mark} (v : contained m a s=true) :
    EveryQuote.Sub m a s := by
  intro j hj on
  change a j=true at on
  simpa [on,eqB,lit] using (allTests_iff _ _).mp v j hj

private theorem one_iff (n : Nat) (v : Mark) :
    oneTest n v=true ↔ ∃i,i<n ∧ v i=true := by
  refine ⟨oneTest_sound n v,?_⟩
  rintro ⟨i,l,y⟩
  induction n with
  | zero => omega
  | succ n ih =>
    rw [oneTest,Bool.or_eq_true]
    by_cases e : i=n
    · subst i;exact Or.inr y
    · exact Or.inl (ih (by omega))

def Patterns (t k m : Nat) (d : Menu) (f : Mark) (i h : Nat) (b : Menu) :=
  (∀s,Lock t k m d (Still f s) i=true ↔
    ∃u,u<h ∧ EveryQuote.Sub m (b u) s) ∧
  (∀u v,u<h → v<h → EveryQuote.Sub m (b u) (b v) → u=v)

def minimal (m h : Nat) (b : Menu) :=
  allTests h fun u => allTests h fun v => sameN u v || !contained m (b u) (b v)

private theorem contained_yes {m : Nat} {a s : Mark} (ok : EveryQuote.Sub m a s) :
    contained m a s=true := by
  apply (allTests_iff _ _).mpr
  intro j hj
  cases e : a j
  · rfl
  · exact ok j hj e

theorem patterns (t k m : Nat) (d : Menu) (f : Mark) (i h : Nat) (b : Menu)
    (survey : cube m (fun s => Lock t k m d (Still f s) i == active m h b s)=true)
    (small : minimal m h b=true) : Patterns t k m d f i h b := by
  constructor
  · intro s
    obtain ⟨v,eq,u⟩ := cube_ok _ _ survey s
    have sameGate : Lock t k m d (Still f v) i=active m h b v := eq_of_beq u
    have fix : ∀j,j<m → Still f s j=Still f v j := by
      intro j hj;unfold Still;rw [eq j hj]
    constructor
    · intro yes
      obtain ⟨a,l,y,only⟩ := (lock_law _ _ _ _ _ _).mp yes
      have hit : Lock t k m d (Still f v) i=true :=
        (lock_law _ _ _ _ _ _).mpr ⟨a,l,y,fun j hj ne z => Eq.trans (fix j hj).symm (only j hj ne z)⟩
      rw [sameGate] at hit
      obtain ⟨x,hx,w⟩ := oneTest_sound _ _ hit
      exact ⟨x,hx,fun j hj on => Eq.trans (eq j hj) (subset_ok w j hj on)⟩
    · rintro ⟨x,hx,y⟩
      have ok : EveryQuote.Sub m (b x) v := fun j hj on => Eq.trans (eq j hj).symm (y _ hj on)
      have hit : active m h b v=true := (one_iff _ _).mpr ⟨x,hx,contained_yes ok⟩
      rw [← sameGate] at hit
      obtain ⟨a,l,h',only⟩ := (lock_law _ _ _ _ _ _).mp hit
      exact (lock_law _ _ _ _ _ _).mpr ⟨a,l,h',fun j hj ne z => Eq.trans (fix j hj) (only j hj ne z)⟩
  · intro x y hx hy sub
    have u := (allTests_iff _ _).mp ((allTests_iff _ _).mp small x hx) y hy
    simpa [contained_yes sub,sameN] using u

def explains (t k m : Nat) (d : Menu) (f : Mark) (i : Nat) (a b : Mark) :=
  decide (size t a≤k) && (Reads t d i a &&
    allTests m (fun j => ((b j == (!(sameN i j) && Reads t d j a)) && (!b j || !f j))))

theorem example_set (t k m : Nat) (d : Menu) (f : Mark) (i : Nat) (a b : Mark)
    (v : explains t k m d f i a b=true) :
    Alone t k m d f i a ∧ (∀j,j<m → (b j=true ↔ i≠j ∧ Accept t d j a)) := by
  simp only [explains,Bool.and_eq_true,decide_eq_true_eq] at v
  have all := (allTests_iff _ _).mp v.2.2
  have exactSet : ∀j,j<m → (b j=true ↔ i≠j ∧ Accept t d j a) := by
    intro j l
    have e : b j=(!(sameN i j) && Reads t d j a) := eq_of_beq ((Bool.and_eq_true _ _).mp (all j l)).1
    have ok : Reads t d j a=true ↔ Accept t d j a := read_law _ _ _ _
    rw [e,Bool.and_eq_true,ok]
    simp only [Bool.not_eq_true',sameN,decide_eq_false_iff_not]
  refine ⟨⟨v.1,(read_law _ _ _ _).mp v.2.1,?_⟩,exactSet⟩
  intro j hj ne u
  have pass := (exactSet j hj).mpr ⟨ne,u⟩
  have check := ((Bool.and_eq_true _ _).mp (all j hj)).2
  simpa [pass,eqB,off] using check

def raw0 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def keep0 (i : Nat) : Bool := [false, false, true, true, false][i]?.getD false
def matrix0 (i x : Nat) : Bool := ([[false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false]][i]?.getD [])[x]?.getD false
theorem report_0 : Report 4 1 5 raw0 keep0 matrix0 false := by
  exact report 4 1 5 raw0 keep0 matrix0 false rfl rfl rfl
def rank0 (i : Nat) : Nat := [1, 2, 4, 0, 3][i]?.getD 0
theorem foil_0 : Foil 4 1 5 raw0 keep0 3 rank0 := by
  exact foil report_0 3 rank0 (by decide) rfl rfl rfl
def sets0_2 (i x : Nat) : Bool := ([[false, false, false, false, false]][i]?.getD [])[x]?.getD false
theorem choices_0_2 : Patterns 4 1 5 raw0 keep0 2 1 sets0_2 := by
  exact patterns 4 1 5 raw0 keep0 2 1 sets0_2 rfl rfl
def test0_2_0 (i : Nat) : Bool := [false, false, true, false][i]?.getD false
theorem witness_0_2_0 : Alone 4 1 5 raw0 keep0 2 test0_2_0 ∧ (∀x,x<5 → (sets0_2 0 x=true ↔ 2≠x ∧ Accept 4 raw0 x test0_2_0)) := by
  exact example_set 4 1 5 raw0 keep0 2 test0_2_0 (sets0_2 0) rfl
def sets0_3 (i x : Nat) : Bool := ([[false, true, false, false, false], [true, false, false, false, true]][i]?.getD [])[x]?.getD false
theorem choices_0_3 : Patterns 4 1 5 raw0 keep0 3 2 sets0_3 := by
  exact patterns 4 1 5 raw0 keep0 3 2 sets0_3 rfl rfl
def test0_3_0 (i : Nat) : Bool := [false, true, false, false][i]?.getD false
theorem witness_0_3_0 : Alone 4 1 5 raw0 keep0 3 test0_3_0 ∧ (∀x,x<5 → (sets0_3 0 x=true ↔ 3≠x ∧ Accept 4 raw0 x test0_3_0)) := by
  exact example_set 4 1 5 raw0 keep0 3 test0_3_0 (sets0_3 0) rfl
def test0_3_1 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem witness_0_3_1 : Alone 4 1 5 raw0 keep0 3 test0_3_1 ∧ (∀x,x<5 → (sets0_3 1 x=true ↔ 3≠x ∧ Accept 4 raw0 x test0_3_1)) := by
  exact example_set 4 1 5 raw0 keep0 3 test0_3_1 (sets0_3 1) rfl

def raw1 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def keep1 (i : Nat) : Bool := [true, true, true, false, false][i]?.getD false
def matrix1 (i x : Nat) : Bool := ([[false, false, false, true, true], [false, false, false, true, false], [false, false, false, false, false], [false, false, false, false, false], [false, false, false, false, false]][i]?.getD [])[x]?.getD false
theorem report_1 : Report 4 1 5 raw1 keep1 matrix1 true := by
  exact report 4 1 5 raw1 keep1 matrix1 true rfl rfl rfl
def sets1_0 (i x : Nat) : Bool := ([[false, false, false, true, true]][i]?.getD [])[x]?.getD false
theorem choices_1_0 : Patterns 4 1 5 raw1 keep1 0 1 sets1_0 := by
  exact patterns 4 1 5 raw1 keep1 0 1 sets1_0 rfl rfl
def test1_0_0 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem witness_1_0_0 : Alone 4 1 5 raw1 keep1 0 test1_0_0 ∧ (∀x,x<5 → (sets1_0 0 x=true ↔ 0≠x ∧ Accept 4 raw1 x test1_0_0)) := by
  exact example_set 4 1 5 raw1 keep1 0 test1_0_0 (sets1_0 0) rfl
def sets1_1 (i x : Nat) : Bool := ([[false, false, false, true, false]][i]?.getD [])[x]?.getD false
theorem choices_1_1 : Patterns 4 1 5 raw1 keep1 1 1 sets1_1 := by
  exact patterns 4 1 5 raw1 keep1 1 1 sets1_1 rfl rfl
def test1_1_0 (i : Nat) : Bool := [false, true, false, false][i]?.getD false
theorem witness_1_1_0 : Alone 4 1 5 raw1 keep1 1 test1_1_0 ∧ (∀x,x<5 → (sets1_1 0 x=true ↔ 1≠x ∧ Accept 4 raw1 x test1_1_0)) := by
  exact example_set 4 1 5 raw1 keep1 1 test1_1_0 (sets1_1 0) rfl
def sets1_2 (i x : Nat) : Bool := ([[false, false, false, false, false]][i]?.getD [])[x]?.getD false
theorem choices_1_2 : Patterns 4 1 5 raw1 keep1 2 1 sets1_2 := by
  exact patterns 4 1 5 raw1 keep1 2 1 sets1_2 rfl rfl
def test1_2_0 (i : Nat) : Bool := [false, false, true, false][i]?.getD false
theorem witness_1_2_0 : Alone 4 1 5 raw1 keep1 2 test1_2_0 ∧ (∀x,x<5 → (sets1_2 0 x=true ↔ 2≠x ∧ Accept 4 raw1 x test1_2_0)) := by
  exact example_set 4 1 5 raw1 keep1 2 test1_2_0 (sets1_2 0) rfl

def raw2 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def keep2 (i : Nat) : Bool := [false, true, true, false, true][i]?.getD false
def matrix2 (i x : Nat) : Bool := ([[false, false, false, false, false], [false, false, false, true, false], [false, false, false, false, false], [false, false, false, false, false], [true, false, false, true, false]][i]?.getD [])[x]?.getD false
theorem report_2 : Report 4 1 5 raw2 keep2 matrix2 true := by
  exact report 4 1 5 raw2 keep2 matrix2 true rfl rfl rfl
def sets2_1 (i x : Nat) : Bool := ([[false, false, false, true, false]][i]?.getD [])[x]?.getD false
theorem choices_2_1 : Patterns 4 1 5 raw2 keep2 1 1 sets2_1 := by
  exact patterns 4 1 5 raw2 keep2 1 1 sets2_1 rfl rfl
def test2_1_0 (i : Nat) : Bool := [false, true, false, false][i]?.getD false
theorem witness_2_1_0 : Alone 4 1 5 raw2 keep2 1 test2_1_0 ∧ (∀x,x<5 → (sets2_1 0 x=true ↔ 1≠x ∧ Accept 4 raw2 x test2_1_0)) := by
  exact example_set 4 1 5 raw2 keep2 1 test2_1_0 (sets2_1 0) rfl
def sets2_2 (i x : Nat) : Bool := ([[false, false, false, false, false]][i]?.getD [])[x]?.getD false
theorem choices_2_2 : Patterns 4 1 5 raw2 keep2 2 1 sets2_2 := by
  exact patterns 4 1 5 raw2 keep2 2 1 sets2_2 rfl rfl
def test2_2_0 (i : Nat) : Bool := [false, false, true, false][i]?.getD false
theorem witness_2_2_0 : Alone 4 1 5 raw2 keep2 2 test2_2_0 ∧ (∀x,x<5 → (sets2_2 0 x=true ↔ 2≠x ∧ Accept 4 raw2 x test2_2_0)) := by
  exact example_set 4 1 5 raw2 keep2 2 test2_2_0 (sets2_2 0) rfl
def sets2_4 (i x : Nat) : Bool := ([[true, false, false, true, false]][i]?.getD [])[x]?.getD false
theorem choices_2_4 : Patterns 4 1 5 raw2 keep2 4 1 sets2_4 := by
  exact patterns 4 1 5 raw2 keep2 4 1 sets2_4 rfl rfl
def test2_4_0 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem witness_2_4_0 : Alone 4 1 5 raw2 keep2 4 test2_4_0 ∧ (∀x,x<5 → (sets2_4 0 x=true ↔ 4≠x ∧ Accept 4 raw2 x test2_4_0)) := by
  exact example_set 4 1 5 raw2 keep2 4 test2_4_0 (sets2_4 0) rfl

def raw3 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def keep3 (i : Nat) : Bool := [false, false, true, true, false][i]?.getD false
def absent3 (i : Nat) : Bool := [true, false, false, true][i]?.getD false
theorem report_3 : ¬FinalOnly 4 2 5 raw3 keep3 := by
  exact lost 4 2 5 raw3 keep3 absent3 4 (by decide) (by decide) rfl rfl

def raw4 (i x : Nat) : Bool := ([[false, false], [false, true], [true, false]][i]?.getD [])[x]?.getD false
def keep4 (i : Nat) : Bool := [true, false, false][i]?.getD false
def matrix4 (i x : Nat) : Bool := ([[false, false, false], [false, false, false], [false, false, false]][i]?.getD [])[x]?.getD false
theorem report_4 : Report 2 1 3 raw4 keep4 matrix4 false := by
  exact report 2 1 3 raw4 keep4 matrix4 false rfl rfl rfl
def rank4 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
theorem foil_4 : Foil 2 1 3 raw4 keep4 0 rank4 := by
  exact foil report_4 0 rank4 (by decide) rfl rfl rfl
def sets4_0 (i x : Nat) : Bool := ([[false, true, false], [false, false, true]][i]?.getD [])[x]?.getD false
theorem choices_4_0 : Patterns 2 1 3 raw4 keep4 0 2 sets4_0 := by
  exact patterns 2 1 3 raw4 keep4 0 2 sets4_0 rfl rfl
def test4_0_0 (i : Nat) : Bool := [true, false][i]?.getD false
theorem witness_4_0_0 : Alone 2 1 3 raw4 keep4 0 test4_0_0 ∧ (∀x,x<3 → (sets4_0 0 x=true ↔ 0≠x ∧ Accept 2 raw4 x test4_0_0)) := by
  exact example_set 2 1 3 raw4 keep4 0 test4_0_0 (sets4_0 0) rfl
def test4_0_1 (i : Nat) : Bool := [false, true][i]?.getD false
theorem witness_4_0_1 : Alone 2 1 3 raw4 keep4 0 test4_0_1 ∧ (∀x,x<3 → (sets4_0 1 x=true ↔ 0≠x ∧ Accept 2 raw4 x test4_0_1)) := by
  exact example_set 2 1 3 raw4 keep4 0 test4_0_1 (sets4_0 1) rfl

def raw5 (i x : Nat) : Bool := ([[false, false], [false, true], [true, false]][i]?.getD [])[x]?.getD false
def keep5 (i : Nat) : Bool := [true, false, false][i]?.getD false
def matrix5 (i x : Nat) : Bool := ([[false, false, false], [false, false, false], [false, false, false]][i]?.getD [])[x]?.getD false
theorem report_5 : Report 2 2 3 raw5 keep5 matrix5 true := by
  exact report 2 2 3 raw5 keep5 matrix5 true rfl rfl rfl
def sets5_0 (i x : Nat) : Bool := ([[false, false, false]][i]?.getD [])[x]?.getD false
theorem choices_5_0 : Patterns 2 2 3 raw5 keep5 0 1 sets5_0 := by
  exact patterns 2 2 3 raw5 keep5 0 1 sets5_0 rfl rfl
def test5_0_0 (i : Nat) : Bool := [true, true][i]?.getD false
theorem witness_5_0_0 : Alone 2 2 3 raw5 keep5 0 test5_0_0 ∧ (∀x,x<3 → (sets5_0 0 x=true ↔ 0≠x ∧ Accept 2 raw5 x test5_0_0)) := by
  exact example_set 2 2 3 raw5 keep5 0 test5_0_0 (sets5_0 0) rfl

def raw6 (i x : Nat) : Bool := ([[false, false, false], [true, false, false], [false, true, false], [false, false, true]][i]?.getD [])[x]?.getD false
def keep6 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
def matrix6 (i x : Nat) : Bool := ([[false, false, false, false], [false, false, false, false], [false, false, false, false], [false, false, false, false]][i]?.getD [])[x]?.getD false
theorem report_6 : Report 3 2 4 raw6 keep6 matrix6 false := by
  exact report 3 2 4 raw6 keep6 matrix6 false rfl rfl rfl
def rank6 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
theorem foil_6 : Foil 3 2 4 raw6 keep6 0 rank6 := by
  exact foil report_6 0 rank6 (by decide) rfl rfl rfl
def sets6_0 (i x : Nat) : Bool := ([[false, true, false, false], [false, false, true, false], [false, false, false, true]][i]?.getD [])[x]?.getD false
theorem choices_6_0 : Patterns 3 2 4 raw6 keep6 0 3 sets6_0 := by
  exact patterns 3 2 4 raw6 keep6 0 3 sets6_0 rfl rfl
def test6_0_0 (i : Nat) : Bool := [false, true, true][i]?.getD false
theorem witness_6_0_0 : Alone 3 2 4 raw6 keep6 0 test6_0_0 ∧ (∀x,x<4 → (sets6_0 0 x=true ↔ 0≠x ∧ Accept 3 raw6 x test6_0_0)) := by
  exact example_set 3 2 4 raw6 keep6 0 test6_0_0 (sets6_0 0) rfl
def test6_0_1 (i : Nat) : Bool := [true, false, true][i]?.getD false
theorem witness_6_0_1 : Alone 3 2 4 raw6 keep6 0 test6_0_1 ∧ (∀x,x<4 → (sets6_0 1 x=true ↔ 0≠x ∧ Accept 3 raw6 x test6_0_1)) := by
  exact example_set 3 2 4 raw6 keep6 0 test6_0_1 (sets6_0 1) rfl
def test6_0_2 (i : Nat) : Bool := [true, true, false][i]?.getD false
theorem witness_6_0_2 : Alone 3 2 4 raw6 keep6 0 test6_0_2 ∧ (∀x,x<4 → (sets6_0 2 x=true ↔ 0≠x ∧ Accept 3 raw6 x test6_0_2)) := by
  exact example_set 3 2 4 raw6 keep6 0 test6_0_2 (sets6_0 2) rfl

def raw7 (i x : Nat) : Bool := ([[false, false, false], [true, false, false], [false, true, false]][i]?.getD [])[x]?.getD false
def keep7 (i : Nat) : Bool := [true, false, false][i]?.getD false
def matrix7 (i x : Nat) : Bool := ([[false, false, false], [false, false, false], [false, false, false]][i]?.getD [])[x]?.getD false
theorem report_7 : Report 3 2 3 raw7 keep7 matrix7 true := by
  exact report 3 2 3 raw7 keep7 matrix7 true rfl rfl rfl
def sets7_0 (i x : Nat) : Bool := ([[false, false, false]][i]?.getD [])[x]?.getD false
theorem choices_7_0 : Patterns 3 2 3 raw7 keep7 0 1 sets7_0 := by
  exact patterns 3 2 3 raw7 keep7 0 1 sets7_0 rfl rfl
def test7_0_0 (i : Nat) : Bool := [true, true, false][i]?.getD false
theorem witness_7_0_0 : Alone 3 2 3 raw7 keep7 0 test7_0_0 ∧ (∀x,x<3 → (sets7_0 0 x=true ↔ 0≠x ∧ Accept 3 raw7 x test7_0_0)) := by
  exact example_set 3 2 3 raw7 keep7 0 test7_0_0 (sets7_0 0) rfl

def raw8 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
def keep8 (i : Nat) : Bool := [][i]?.getD false
def matrix8 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem report_8 : Report 0 0 0 raw8 keep8 matrix8 true := by
  exact report 0 0 0 raw8 keep8 matrix8 true rfl rfl rfl

def raw9 (i x : Nat) : Bool := ([[], []][i]?.getD [])[x]?.getD false
def keep9 (i : Nat) : Bool := [true, true][i]?.getD false
theorem report_9 : ¬FinalOnly 0 0 2 raw9 keep9 := by
  exact no_sole 0 0 2 raw9 keep9 0 (by decide) rfl rfl

def raw10 (i x : Nat) : Bool := ([[]][i]?.getD [])[x]?.getD false
def keep10 (i : Nat) : Bool := [false][i]?.getD false
def absent10 (i : Nat) : Bool := [][i]?.getD false
theorem report_10 : ¬FinalOnly 0 1 1 raw10 keep10 := by
  exact lost 0 1 1 raw10 keep10 absent10 0 (by decide) (by decide) rfl rfl

def raw11 (i x : Nat) : Bool := ([[true, true], [true, true], [false, false]][i]?.getD [])[x]?.getD false
def keep11 (i : Nat) : Bool := [false, true, false][i]?.getD false
def matrix11 (i x : Nat) : Bool := ([[false, false, false], [true, false, true], [false, false, false]][i]?.getD [])[x]?.getD false
theorem report_11 : Report 2 0 3 raw11 keep11 matrix11 true := by
  exact report 2 0 3 raw11 keep11 matrix11 true rfl rfl rfl
def sets11_1 (i x : Nat) : Bool := ([[true, false, true]][i]?.getD [])[x]?.getD false
theorem choices_11_1 : Patterns 2 0 3 raw11 keep11 1 1 sets11_1 := by
  exact patterns 2 0 3 raw11 keep11 1 1 sets11_1 rfl rfl
def test11_1_0 (i : Nat) : Bool := [false, false][i]?.getD false
theorem witness_11_1_0 : Alone 2 0 3 raw11 keep11 1 test11_1_0 ∧ (∀x,x<3 → (sets11_1 0 x=true ↔ 1≠x ∧ Accept 2 raw11 x test11_1_0)) := by
  exact example_set 2 0 3 raw11 keep11 1 test11_1_0 (sets11_1 0) rfl

def raw12 (i x : Nat) : Bool := ([[false, true], [true, false], [false, false], [true, true]][i]?.getD [])[x]?.getD false
def keep12 (i : Nat) : Bool := [false, false, true, true][i]?.getD false
theorem report_12 : ¬FinalOnly 2 1 4 raw12 keep12 := by
  exact no_sole 2 1 4 raw12 keep12 3 (by decide) rfl rfl

def raw13 (i x : Nat) : Bool := ([[false], [true], [true]][i]?.getD [])[x]?.getD false
def keep13 (i : Nat) : Bool := [true, false, false][i]?.getD false
def matrix13 (i x : Nat) : Bool := ([[false, false, false], [false, false, false], [false, false, false]][i]?.getD [])[x]?.getD false
theorem report_13 : Report 1 1 3 raw13 keep13 matrix13 true := by
  exact report 1 1 3 raw13 keep13 matrix13 true rfl rfl rfl
def sets13_0 (i x : Nat) : Bool := ([[false, false, false]][i]?.getD [])[x]?.getD false
theorem choices_13_0 : Patterns 1 1 3 raw13 keep13 0 1 sets13_0 := by
  exact patterns 1 1 3 raw13 keep13 0 1 sets13_0 rfl rfl
def test13_0_0 (i : Nat) : Bool := [true][i]?.getD false
theorem witness_13_0_0 : Alone 1 1 3 raw13 keep13 0 test13_0_0 ∧ (∀x,x<3 → (sets13_0 0 x=true ↔ 0≠x ∧ Accept 1 raw13 x test13_0_0)) := by
  exact example_set 1 1 3 raw13 keep13 0 test13_0_0 (sets13_0 0) rfl
