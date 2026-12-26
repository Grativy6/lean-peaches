import BeforeGroups
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups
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

def ruleOK (t k m : Nat) (d : Menu) (f : Mark) (i : Nat) (s : Mark) :=
  !Gate t k m d f i s && allTests m (fun j => !s j ||
    (!f j && Gate t k m d f i (Erase s j)))

def packOK (t k m : Nat) (d : Menu) (f : Mark) (w i h : Nat) (b : Menu) :=
  allTests h (fun j => decide (size m (b j)≤w) && ruleOK t k m d f i (b j)) &&
    cube m (fun s => Gate t k m d f i s || active m h b s)

def Row (t k m : Nat) (d : Menu) (f : Mark) (w i h : Nat) (b : Menu) :=
  (∀j,j<h → PrimeGroup t k m d f i (b j) ∧ size m (b j)≤w) ∧
    ∀s,PrimeGroup t k m d f i s →
      ∃j,j<h ∧ (∀x,x<m → b j x=s x) ∧ size m s≤w

theorem reachable (t k m : Nat) (d : Menu) (f : Mark)
    (reach : sound t k m d f=true) : FinalOnly t k m d f := by
  obtain ⟨ok,all⟩ := (Bool.and_eq_true _ _).mp reach
  refine ⟨coverage ok,?_⟩
  intro i hi on
  have u := (allTests_iff _ _).mp all i hi
  change f i=true at on
  apply (lock_law _ _ _ _ _ _).mp
  simpa [on,eqB,lit] using u

private theorem rule_ok {t k m i : Nat} {d : Menu} {f s : Mark}
    (x : ruleOK t k m d f i s=true) : PrimeGroup t k m d f i s := by
  obtain ⟨zero',yes⟩ := (Bool.and_eq_true _ _).mp x
  have all : ∀j,j<m → s j=true → f j=false ∧ Gate t k m d f i (Erase s j)=true := by
    intro j hj on
    simpa [on] using (allTests_iff _ _).mp yes j hj
  exact ⟨fun j l b => (all j l b).1,by simpa [eqB,off] using zero',fun j l b => (all j l b).2⟩

private theorem size_same {m : Nat} {s v : Mark} (e : ∀i,i<m → s i=v i) : size m s=size m v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [size,size,ih (fun i l => e i (Nat.lt_succ_of_lt l)),e m (Nat.lt_succ_self m)]

theorem check_row {t k m : Nat} {d : Menu} {f : Mark} (ok : FinalOnly t k m d f)
    (w i h : Nat) (b : Menu) (hi : i<m) (on : f i=true)
    (audit : packOK t k m d f w i h b=true) : Row t k m d f w i h b := by
  have focus : Focus t k m d f i := ⟨ok,hi,on⟩
  obtain ⟨each,survey⟩ := (Bool.and_eq_true _ _).mp audit
  have all : ∀j,j<h → PrimeGroup t k m d f i (b j) ∧ size m (b j)≤w := by
    intro j hj
    obtain ⟨l,good⟩ := (Bool.and_eq_true _ _).mp ((allTests_iff _ _).mp each j hj)
    exact ⟨rule_ok good,of_decide_eq_true l⟩
  refine ⟨all,?_⟩
  intro s core
  obtain ⟨v,eq,test⟩ := cube_ok _ _ survey s
  have failed : Gate t k m d f i v=false := by
    cases y : Gate t k m d f i v with
    | false => rfl
    | true =>
      obtain ⟨a,l,p,only⟩ := (lock_law _ _ _ _ _ _).mp y
      have hit : Gate t k m d f i s=true := by
        apply (lock_law _ _ _ _ _ _).mpr
        refine ⟨a,l,p,?_⟩
        intro j hj ne pass
        have x := only _ hj ne pass
        unfold Live Still Opposite at x ⊢
        rw [eq _ hj];exact x
      exact Bool.noConfusion (Eq.trans (Eq.symm core.2.1) hit)
  rw [failed] at test
  obtain ⟨j,hj,sub⟩ := oneTest_sound h (fun x => contained m (b x) v) test
  obtain ⟨z,width⟩ := all j hj
  have req := (group_law _ _ _ _ _ _ _ focus z.1).mpr z.2.1
  have miss : ¬EarlierOne m (Avoid m f i s) i (b j) := by
    rintro ⟨x,hx,u,early⟩
    have member := Eq.trans (eq _ hx) (show v x=true from subset_ok sub x hx u)
    exact (avoid_law _ _ _ _ _ _ _ focus core.1).2.1 ⟨x,hx,member,early⟩
  have same : ∀x,x<m → b j x=s x :=
    (one_law _ _ _ _ _ _ _ _ _ focus core hi on z.1 req miss).2
  exact ⟨j,hj,same,by rw [← size_same same];exact width⟩

theorem minimum {t k m : Nat} {d : Menu} {f : Mark} (ok : FinalOnly t k m d f) (w : Nat)
    (upper : ∀i,i<m → f i=true → ∀s,PrimeGroup t k m d f i s → size m s≤w)
    (lower : w=0 ∨ ∃i s,i<m ∧ f i=true ∧ PrimeGroup t k m d f i s ∧ size m s=w) :
    ∀p, ExactWidth t k m d f p ↔ w≤p := by
  intro p
  constructor
  · intro good
    rcases lower with z|⟨i,s,hi,on,core,num⟩
    · omega
    · rw [← num];exact (depth_law _ _ _ _ _ _ ok).mp good i hi on s core
  · intro h;apply (depth_law _ _ _ _ _ p ok).mpr
    exact fun i hi on s core => Nat.le_trans (upper i hi on s core) h

def Example (t k m : Nat) (d : Menu) (f : Mark) (i : Nat) (s : Mark) (r : View) :=
  let p := Avoid m f i s
  (∀x,x<m → r x=p x) ∧ Order m p ∧ ¬EarlierOne m p i s ∧ ¬Ends t k m d p f ∧
  (∀j,j<m → f j=true → ∀a,Group m f a → Required t k m d f j a →
    ¬EarlierOne m p j a → j=i ∧ (∀x,x<m → a x=s x))

theorem example_rule {t k m : Nat} {d : Menu} {f : Mark} {i : Nat} {s : Mark}
    (z : Focus t k m d f i) (u : PrimeGroup t k m d f i s) (r : View)
    (v : allTests m (fun x => sameN (r x) (Avoid m f i s x))=true) :
    Example t k m d f i s r := by
  obtain ⟨ord,miss,_⟩ := (BeforeGroups.avoid_law _ _ _ _ _ _ _ z u.1)
  refine ⟨?_,ord,miss,removal_law _ _ _ _ _ _ _ z u,?_⟩
  · intro x hx;exact of_decide_eq_true ((allTests_iff _ _).mp v x hx)
  · exact fun j hj on a valid need fail => one_law _ _ _ _ _ _ _ _ _ z u hj on valid need fail

def PrivateTest (t k m : Nat) (d : Menu) (f : Mark) (i : Nat) (s : Mark) (j : Nat) (a : Mark) :=
  j<m ∧ s j=true ∧ Alone t k m d f i a ∧ Accept t d j a ∧
  (∀x,x<m → s x=true → Accept t d x a → x=j)
def privateOK (t k m : Nat) (d : Menu) (f : Mark) (i : Nat) (s : Mark) (j : Nat) (a : Mark) :=
  decide (size t a≤k) && (Reads t d i a && (Reads t d j a &&
    allTests m (fun x => !Reads t d x a || ((sameN i x || !f x) && (sameN x j || !s x)))))
theorem exhibit (t k m : Nat) (d : Menu) (f : Mark) (i : Nat) (s : Mark) (j : Nat) (a : Mark)
    (l : j<m) (on : s j=true) (v : privateOK t k m d f i s j a=true) :
    PrivateTest t k m d f i s j a := by
  simp only [privateOK,Bool.and_eq_true,decide_eq_true_eq] at v
  have ir : ∀x,x<m → Accept t d x a → ((i=x ∨ f x=false) ∧ (x=j ∨ s x=false)) := by
    intro x hx p
    have yes : Reads t d x a=true := (read_law _ _ _ _).mpr p
    simpa [yes,sameN] using (allTests_iff _ _).mp v.2.2.2 x hx
  refine ⟨l,on,⟨v.1,(read_law _ _ _ _).mp v.2.1,?_⟩,(read_law _ _ _ _).mp v.2.2.1,?_⟩
  · intro x hx diff p
    exact (ir x hx p).1.resolve_left diff
  · intro x hx marked p
    exact (ir x hx p).2.resolve_right (fun h => Bool.noConfusion (Eq.trans marked.symm h))

def raw0 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def keep0 (i : Nat) : Bool := [false, false, true, true, false][i]?.getD false
theorem report_0 : FinalOnly 4 1 5 raw0 keep0 := by
  exact reachable 4 1 5 raw0 keep0 rfl
def groups0_2 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem row_0_2 : Row 4 1 5 raw0 keep0 2 2 0 groups0_2 := by
  exact check_row report_0 2 2 0 groups0_2 (by decide) rfl rfl
def groups0_3 (i x : Nat) : Bool := ([[true, true, false, false, false], [false, true, false, false, true]][i]?.getD [])[x]?.getD false
theorem row_0_3 : Row 4 1 5 raw0 keep0 2 3 2 groups0_3 := by
  exact check_row report_0 2 3 2 groups0_3 (by decide) rfl rfl
def rank0_3_0 (i : Nat) : Nat := [2, 3, 4, 1, 0][i]?.getD 0
theorem foil_0_3_0 : Example 4 1 5 raw0 keep0 3 (groups0_3 0) rank0_3_0 := by
  exact example_rule (t:=4) (k:=1) (m:=5) (d:=raw0) (f:=keep0) (i:=3) (s:=(groups0_3 0)) ⟨report_0,by unfold ltN;decide,rfl⟩ (row_0_3.1 0 (by decide)).1 rank0_3_0 rfl
def test0_3_0_0 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem item_0_3_0_0 : PrivateTest 4 1 5 raw0 keep0 3 (groups0_3 0) 0 test0_3_0_0 := by
  exact exhibit 4 1 5 raw0 keep0 3 (groups0_3 0) 0 test0_3_0_0 (by decide) rfl rfl
def test0_3_0_1 (i : Nat) : Bool := [false, true, false, false][i]?.getD false
theorem item_0_3_0_1 : PrivateTest 4 1 5 raw0 keep0 3 (groups0_3 0) 1 test0_3_0_1 := by
  exact exhibit 4 1 5 raw0 keep0 3 (groups0_3 0) 1 test0_3_0_1 (by decide) rfl rfl
def rank0_3_1 (i : Nat) : Nat := [0, 2, 4, 1, 3][i]?.getD 0
theorem foil_0_3_1 : Example 4 1 5 raw0 keep0 3 (groups0_3 1) rank0_3_1 := by
  exact example_rule (t:=4) (k:=1) (m:=5) (d:=raw0) (f:=keep0) (i:=3) (s:=(groups0_3 1)) ⟨report_0,by unfold ltN;decide,rfl⟩ (row_0_3.1 1 (by decide)).1 rank0_3_1 rfl
def test0_3_1_1 (i : Nat) : Bool := [false, true, false, false][i]?.getD false
theorem item_0_3_1_1 : PrivateTest 4 1 5 raw0 keep0 3 (groups0_3 1) 1 test0_3_1_1 := by
  exact exhibit 4 1 5 raw0 keep0 3 (groups0_3 1) 1 test0_3_1_1 (by decide) rfl rfl
def test0_3_1_4 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem item_0_3_1_4 : PrivateTest 4 1 5 raw0 keep0 3 (groups0_3 1) 4 test0_3_1_4 := by
  exact exhibit 4 1 5 raw0 keep0 3 (groups0_3 1) 4 test0_3_1_4 (by decide) rfl rfl
theorem width_0 : ∀p,ExactWidth 4 1 5 raw0 keep0 p ↔ 2≤p := by
  apply minimum report_0 2
  · intro i hi on s core
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_0_2.2 s core;exact l
    rename_i i
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_0_3.2 s core;exact l
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    omega
  · exact Or.inr ⟨3,groups0_3 1,by decide,rfl,(row_0_3.1 1 (by decide)).1,rfl⟩

def raw1 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def keep1 (i : Nat) : Bool := [true, true, true, false, false][i]?.getD false
theorem report_1 : FinalOnly 4 1 5 raw1 keep1 := by
  exact reachable 4 1 5 raw1 keep1 rfl
def groups1_0 (i x : Nat) : Bool := ([[false, false, false, true, false], [false, false, false, false, true]][i]?.getD [])[x]?.getD false
theorem row_1_0 : Row 4 1 5 raw1 keep1 1 0 2 groups1_0 := by
  exact check_row report_1 1 0 2 groups1_0 (by decide) rfl rfl
def rank1_0_0 (i : Nat) : Nat := [1, 3, 4, 2, 0][i]?.getD 0
theorem foil_1_0_0 : Example 4 1 5 raw1 keep1 0 (groups1_0 0) rank1_0_0 := by
  exact example_rule (t:=4) (k:=1) (m:=5) (d:=raw1) (f:=keep1) (i:=0) (s:=(groups1_0 0)) ⟨report_1,by unfold ltN;decide,rfl⟩ (row_1_0.1 0 (by decide)).1 rank1_0_0 rfl
def test1_0_0_3 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem item_1_0_0_3 : PrivateTest 4 1 5 raw1 keep1 0 (groups1_0 0) 3 test1_0_0_3 := by
  exact exhibit 4 1 5 raw1 keep1 0 (groups1_0 0) 3 test1_0_0_3 (by decide) rfl rfl
def rank1_0_1 (i : Nat) : Nat := [1, 3, 4, 0, 2][i]?.getD 0
theorem foil_1_0_1 : Example 4 1 5 raw1 keep1 0 (groups1_0 1) rank1_0_1 := by
  exact example_rule (t:=4) (k:=1) (m:=5) (d:=raw1) (f:=keep1) (i:=0) (s:=(groups1_0 1)) ⟨report_1,by unfold ltN;decide,rfl⟩ (row_1_0.1 1 (by decide)).1 rank1_0_1 rfl
def test1_0_1_4 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem item_1_0_1_4 : PrivateTest 4 1 5 raw1 keep1 0 (groups1_0 1) 4 test1_0_1_4 := by
  exact exhibit 4 1 5 raw1 keep1 0 (groups1_0 1) 4 test1_0_1_4 (by decide) rfl rfl
def groups1_1 (i x : Nat) : Bool := ([[false, false, false, true, false]][i]?.getD [])[x]?.getD false
theorem row_1_1 : Row 4 1 5 raw1 keep1 1 1 1 groups1_1 := by
  exact check_row report_1 1 1 1 groups1_1 (by decide) rfl rfl
def rank1_1_0 (i : Nat) : Nat := [3, 1, 4, 2, 0][i]?.getD 0
theorem foil_1_1_0 : Example 4 1 5 raw1 keep1 1 (groups1_1 0) rank1_1_0 := by
  exact example_rule (t:=4) (k:=1) (m:=5) (d:=raw1) (f:=keep1) (i:=1) (s:=(groups1_1 0)) ⟨report_1,by unfold ltN;decide,rfl⟩ (row_1_1.1 0 (by decide)).1 rank1_1_0 rfl
def test1_1_0_3 (i : Nat) : Bool := [false, true, false, false][i]?.getD false
theorem item_1_1_0_3 : PrivateTest 4 1 5 raw1 keep1 1 (groups1_1 0) 3 test1_1_0_3 := by
  exact exhibit 4 1 5 raw1 keep1 1 (groups1_1 0) 3 test1_1_0_3 (by decide) rfl rfl
def groups1_2 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem row_1_2 : Row 4 1 5 raw1 keep1 1 2 0 groups1_2 := by
  exact check_row report_1 1 2 0 groups1_2 (by decide) rfl rfl
theorem width_1 : ∀p,ExactWidth 4 1 5 raw1 keep1 p ↔ 1≤p := by
  apply minimum report_1 1
  · intro i hi on s core
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_1_0.2 s core;exact l
    rename_i i
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_1_1.2 s core;exact l
    rename_i i
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_1_2.2 s core;exact l
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    omega
  · exact Or.inr ⟨1,groups1_1 0,by decide,rfl,(row_1_1.1 0 (by decide)).1,rfl⟩

def raw2 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, false], [false, false, true, true], [false, true, true, false]][i]?.getD [])[x]?.getD false
def keep2 (i : Nat) : Bool := [false, false, true, true, false][i]?.getD false
def absent2 (i : Nat) : Bool := [true, false, false, true][i]?.getD false
theorem report_2 : ¬FinalOnly 4 2 5 raw2 keep2 := by
  exact lost 4 2 5 raw2 keep2 absent2 4 (by decide) (by decide) rfl rfl

def raw3 (i x : Nat) : Bool := ([[false, false], [false, true], [true, false]][i]?.getD [])[x]?.getD false
def keep3 (i : Nat) : Bool := [true, false, false][i]?.getD false
theorem report_3 : FinalOnly 2 1 3 raw3 keep3 := by
  exact reachable 2 1 3 raw3 keep3 rfl
def groups3_0 (i x : Nat) : Bool := ([[false, true, true]][i]?.getD [])[x]?.getD false
theorem row_3_0 : Row 2 1 3 raw3 keep3 2 0 1 groups3_0 := by
  exact check_row report_3 2 0 1 groups3_0 (by decide) rfl rfl
def rank3_0_0 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
theorem foil_3_0_0 : Example 2 1 3 raw3 keep3 0 (groups3_0 0) rank3_0_0 := by
  exact example_rule (t:=2) (k:=1) (m:=3) (d:=raw3) (f:=keep3) (i:=0) (s:=(groups3_0 0)) ⟨report_3,by unfold ltN;decide,rfl⟩ (row_3_0.1 0 (by decide)).1 rank3_0_0 rfl
def test3_0_0_1 (i : Nat) : Bool := [true, false][i]?.getD false
theorem item_3_0_0_1 : PrivateTest 2 1 3 raw3 keep3 0 (groups3_0 0) 1 test3_0_0_1 := by
  exact exhibit 2 1 3 raw3 keep3 0 (groups3_0 0) 1 test3_0_0_1 (by decide) rfl rfl
def test3_0_0_2 (i : Nat) : Bool := [false, true][i]?.getD false
theorem item_3_0_0_2 : PrivateTest 2 1 3 raw3 keep3 0 (groups3_0 0) 2 test3_0_0_2 := by
  exact exhibit 2 1 3 raw3 keep3 0 (groups3_0 0) 2 test3_0_0_2 (by decide) rfl rfl
theorem width_3 : ∀p,ExactWidth 2 1 3 raw3 keep3 p ↔ 2≤p := by
  apply minimum report_3 2
  · intro i hi on s core
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_3_0.2 s core;exact l
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    omega
  · exact Or.inr ⟨0,groups3_0 0,by decide,rfl,(row_3_0.1 0 (by decide)).1,rfl⟩

def raw4 (i x : Nat) : Bool := ([[false, false], [false, true], [true, false]][i]?.getD [])[x]?.getD false
def keep4 (i : Nat) : Bool := [true, false, false][i]?.getD false
theorem report_4 : FinalOnly 2 2 3 raw4 keep4 := by
  exact reachable 2 2 3 raw4 keep4 rfl
def groups4_0 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem row_4_0 : Row 2 2 3 raw4 keep4 0 0 0 groups4_0 := by
  exact check_row report_4 0 0 0 groups4_0 (by decide) rfl rfl
theorem width_4 : ∀p,ExactWidth 2 2 3 raw4 keep4 p ↔ 0≤p := by
  apply minimum report_4 0
  · intro i hi on s core
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_4_0.2 s core;exact l
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    omega
  · exact Or.inl rfl

def raw5 (i x : Nat) : Bool := ([[false, false, false], [true, false, false], [false, true, false], [false, false, true]][i]?.getD [])[x]?.getD false
def keep5 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem report_5 : FinalOnly 3 1 4 raw5 keep5 := by
  exact reachable 3 1 4 raw5 keep5 rfl
def groups5_0 (i x : Nat) : Bool := ([[false, true, true, false], [false, true, false, true], [false, false, true, true]][i]?.getD [])[x]?.getD false
theorem row_5_0 : Row 3 1 4 raw5 keep5 2 0 3 groups5_0 := by
  exact check_row report_5 2 0 3 groups5_0 (by decide) rfl rfl
def rank5_0_0 (i : Nat) : Nat := [1, 2, 3, 0][i]?.getD 0
theorem foil_5_0_0 : Example 3 1 4 raw5 keep5 0 (groups5_0 0) rank5_0_0 := by
  exact example_rule (t:=3) (k:=1) (m:=4) (d:=raw5) (f:=keep5) (i:=0) (s:=(groups5_0 0)) ⟨report_5,by unfold ltN;decide,rfl⟩ (row_5_0.1 0 (by decide)).1 rank5_0_0 rfl
def test5_0_0_1 (i : Nat) : Bool := [false, true, false][i]?.getD false
theorem item_5_0_0_1 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 0) 1 test5_0_0_1 := by
  exact exhibit 3 1 4 raw5 keep5 0 (groups5_0 0) 1 test5_0_0_1 (by decide) rfl rfl
def test5_0_0_2 (i : Nat) : Bool := [true, false, false][i]?.getD false
theorem item_5_0_0_2 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 0) 2 test5_0_0_2 := by
  exact exhibit 3 1 4 raw5 keep5 0 (groups5_0 0) 2 test5_0_0_2 (by decide) rfl rfl
def rank5_0_1 (i : Nat) : Nat := [1, 2, 0, 3][i]?.getD 0
theorem foil_5_0_1 : Example 3 1 4 raw5 keep5 0 (groups5_0 1) rank5_0_1 := by
  exact example_rule (t:=3) (k:=1) (m:=4) (d:=raw5) (f:=keep5) (i:=0) (s:=(groups5_0 1)) ⟨report_5,by unfold ltN;decide,rfl⟩ (row_5_0.1 1 (by decide)).1 rank5_0_1 rfl
def test5_0_1_1 (i : Nat) : Bool := [false, false, true][i]?.getD false
theorem item_5_0_1_1 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 1) 1 test5_0_1_1 := by
  exact exhibit 3 1 4 raw5 keep5 0 (groups5_0 1) 1 test5_0_1_1 (by decide) rfl rfl
def test5_0_1_3 (i : Nat) : Bool := [true, false, false][i]?.getD false
theorem item_5_0_1_3 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 1) 3 test5_0_1_3 := by
  exact exhibit 3 1 4 raw5 keep5 0 (groups5_0 1) 3 test5_0_1_3 (by decide) rfl rfl
def rank5_0_2 (i : Nat) : Nat := [1, 0, 2, 3][i]?.getD 0
theorem foil_5_0_2 : Example 3 1 4 raw5 keep5 0 (groups5_0 2) rank5_0_2 := by
  exact example_rule (t:=3) (k:=1) (m:=4) (d:=raw5) (f:=keep5) (i:=0) (s:=(groups5_0 2)) ⟨report_5,by unfold ltN;decide,rfl⟩ (row_5_0.1 2 (by decide)).1 rank5_0_2 rfl
def test5_0_2_2 (i : Nat) : Bool := [false, false, true][i]?.getD false
theorem item_5_0_2_2 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 2) 2 test5_0_2_2 := by
  exact exhibit 3 1 4 raw5 keep5 0 (groups5_0 2) 2 test5_0_2_2 (by decide) rfl rfl
def test5_0_2_3 (i : Nat) : Bool := [false, true, false][i]?.getD false
theorem item_5_0_2_3 : PrivateTest 3 1 4 raw5 keep5 0 (groups5_0 2) 3 test5_0_2_3 := by
  exact exhibit 3 1 4 raw5 keep5 0 (groups5_0 2) 3 test5_0_2_3 (by decide) rfl rfl
theorem width_5 : ∀p,ExactWidth 3 1 4 raw5 keep5 p ↔ 2≤p := by
  apply minimum report_5 2
  · intro i hi on s core
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_5_0.2 s core;exact l
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    omega
  · exact Or.inr ⟨0,groups5_0 2,by decide,rfl,(row_5_0.1 2 (by decide)).1,rfl⟩

def raw6 (i x : Nat) : Bool := ([[false, false, false], [true, false, false], [false, true, false], [false, false, true]][i]?.getD [])[x]?.getD false
def keep6 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem report_6 : FinalOnly 3 2 4 raw6 keep6 := by
  exact reachable 3 2 4 raw6 keep6 rfl
def groups6_0 (i x : Nat) : Bool := ([[false, true, true, true]][i]?.getD [])[x]?.getD false
theorem row_6_0 : Row 3 2 4 raw6 keep6 3 0 1 groups6_0 := by
  exact check_row report_6 3 0 1 groups6_0 (by decide) rfl rfl
def rank6_0_0 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
theorem foil_6_0_0 : Example 3 2 4 raw6 keep6 0 (groups6_0 0) rank6_0_0 := by
  exact example_rule (t:=3) (k:=2) (m:=4) (d:=raw6) (f:=keep6) (i:=0) (s:=(groups6_0 0)) ⟨report_6,by unfold ltN;decide,rfl⟩ (row_6_0.1 0 (by decide)).1 rank6_0_0 rfl
def test6_0_0_1 (i : Nat) : Bool := [false, true, true][i]?.getD false
theorem item_6_0_0_1 : PrivateTest 3 2 4 raw6 keep6 0 (groups6_0 0) 1 test6_0_0_1 := by
  exact exhibit 3 2 4 raw6 keep6 0 (groups6_0 0) 1 test6_0_0_1 (by decide) rfl rfl
def test6_0_0_2 (i : Nat) : Bool := [true, false, true][i]?.getD false
theorem item_6_0_0_2 : PrivateTest 3 2 4 raw6 keep6 0 (groups6_0 0) 2 test6_0_0_2 := by
  exact exhibit 3 2 4 raw6 keep6 0 (groups6_0 0) 2 test6_0_0_2 (by decide) rfl rfl
def test6_0_0_3 (i : Nat) : Bool := [true, true, false][i]?.getD false
theorem item_6_0_0_3 : PrivateTest 3 2 4 raw6 keep6 0 (groups6_0 0) 3 test6_0_0_3 := by
  exact exhibit 3 2 4 raw6 keep6 0 (groups6_0 0) 3 test6_0_0_3 (by decide) rfl rfl
theorem width_6 : ∀p,ExactWidth 3 2 4 raw6 keep6 p ↔ 3≤p := by
  apply minimum report_6 3
  · intro i hi on s core
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_6_0.2 s core;exact l
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    omega
  · exact Or.inr ⟨0,groups6_0 0,by decide,rfl,(row_6_0.1 0 (by decide)).1,rfl⟩

def raw7 (i x : Nat) : Bool := ([[false, false, false], [false, true, true], [true, false, true], [true, true, false]][i]?.getD [])[x]?.getD false
def keep7 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem report_7 : FinalOnly 3 1 4 raw7 keep7 := by
  exact reachable 3 1 4 raw7 keep7 rfl
def groups7_0 (i x : Nat) : Bool := ([[false, true, true, true]][i]?.getD [])[x]?.getD false
theorem row_7_0 : Row 3 1 4 raw7 keep7 3 0 1 groups7_0 := by
  exact check_row report_7 3 0 1 groups7_0 (by decide) rfl rfl
def rank7_0_0 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
theorem foil_7_0_0 : Example 3 1 4 raw7 keep7 0 (groups7_0 0) rank7_0_0 := by
  exact example_rule (t:=3) (k:=1) (m:=4) (d:=raw7) (f:=keep7) (i:=0) (s:=(groups7_0 0)) ⟨report_7,by unfold ltN;decide,rfl⟩ (row_7_0.1 0 (by decide)).1 rank7_0_0 rfl
def test7_0_0_1 (i : Nat) : Bool := [true, false, false][i]?.getD false
theorem item_7_0_0_1 : PrivateTest 3 1 4 raw7 keep7 0 (groups7_0 0) 1 test7_0_0_1 := by
  exact exhibit 3 1 4 raw7 keep7 0 (groups7_0 0) 1 test7_0_0_1 (by decide) rfl rfl
def test7_0_0_2 (i : Nat) : Bool := [false, true, false][i]?.getD false
theorem item_7_0_0_2 : PrivateTest 3 1 4 raw7 keep7 0 (groups7_0 0) 2 test7_0_0_2 := by
  exact exhibit 3 1 4 raw7 keep7 0 (groups7_0 0) 2 test7_0_0_2 (by decide) rfl rfl
def test7_0_0_3 (i : Nat) : Bool := [false, false, true][i]?.getD false
theorem item_7_0_0_3 : PrivateTest 3 1 4 raw7 keep7 0 (groups7_0 0) 3 test7_0_0_3 := by
  exact exhibit 3 1 4 raw7 keep7 0 (groups7_0 0) 3 test7_0_0_3 (by decide) rfl rfl
theorem width_7 : ∀p,ExactWidth 3 1 4 raw7 keep7 p ↔ 3≤p := by
  apply minimum report_7 3
  · intro i hi on s core
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_7_0.2 s core;exact l
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    omega
  · exact Or.inr ⟨0,groups7_0 0,by decide,rfl,(row_7_0.1 0 (by decide)).1,rfl⟩

def raw8 (i x : Nat) : Bool := ([[], [], []][i]?.getD [])[x]?.getD false
def keep8 (i : Nat) : Bool := [true, false, false][i]?.getD false
theorem report_8 : FinalOnly 0 1 3 raw8 keep8 := by
  exact reachable 0 1 3 raw8 keep8 rfl
def groups8_0 (i x : Nat) : Bool := ([[false, true, false], [false, false, true]][i]?.getD [])[x]?.getD false
theorem row_8_0 : Row 0 1 3 raw8 keep8 1 0 2 groups8_0 := by
  exact check_row report_8 1 0 2 groups8_0 (by decide) rfl rfl
def rank8_0_0 (i : Nat) : Nat := [1, 2, 0][i]?.getD 0
theorem foil_8_0_0 : Example 0 1 3 raw8 keep8 0 (groups8_0 0) rank8_0_0 := by
  exact example_rule (t:=0) (k:=1) (m:=3) (d:=raw8) (f:=keep8) (i:=0) (s:=(groups8_0 0)) ⟨report_8,by unfold ltN;decide,rfl⟩ (row_8_0.1 0 (by decide)).1 rank8_0_0 rfl
def test8_0_0_1 (i : Nat) : Bool := [][i]?.getD false
theorem item_8_0_0_1 : PrivateTest 0 1 3 raw8 keep8 0 (groups8_0 0) 1 test8_0_0_1 := by
  exact exhibit 0 1 3 raw8 keep8 0 (groups8_0 0) 1 test8_0_0_1 (by decide) rfl rfl
def rank8_0_1 (i : Nat) : Nat := [1, 0, 2][i]?.getD 0
theorem foil_8_0_1 : Example 0 1 3 raw8 keep8 0 (groups8_0 1) rank8_0_1 := by
  exact example_rule (t:=0) (k:=1) (m:=3) (d:=raw8) (f:=keep8) (i:=0) (s:=(groups8_0 1)) ⟨report_8,by unfold ltN;decide,rfl⟩ (row_8_0.1 1 (by decide)).1 rank8_0_1 rfl
def test8_0_1_2 (i : Nat) : Bool := [][i]?.getD false
theorem item_8_0_1_2 : PrivateTest 0 1 3 raw8 keep8 0 (groups8_0 1) 2 test8_0_1_2 := by
  exact exhibit 0 1 3 raw8 keep8 0 (groups8_0 1) 2 test8_0_1_2 (by decide) rfl rfl
theorem width_8 : ∀p,ExactWidth 0 1 3 raw8 keep8 p ↔ 1≤p := by
  apply minimum report_8 1
  · intro i hi on s core
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_8_0.2 s core;exact l
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    omega
  · exact Or.inr ⟨0,groups8_0 1,by decide,rfl,(row_8_0.1 1 (by decide)).1,rfl⟩

def raw9 (i x : Nat) : Bool := ([[], []][i]?.getD [])[x]?.getD false
def keep9 (i : Nat) : Bool := [true, true][i]?.getD false
theorem report_9 : ¬FinalOnly 0 0 2 raw9 keep9 := by
  exact no_sole 0 0 2 raw9 keep9 0 (by decide) rfl rfl

def raw10 (i x : Nat) : Bool := ([[]][i]?.getD [])[x]?.getD false
def keep10 (i : Nat) : Bool := [false][i]?.getD false
def absent10 (i : Nat) : Bool := [][i]?.getD false
theorem report_10 : ¬FinalOnly 0 0 1 raw10 keep10 := by
  exact lost 0 0 1 raw10 keep10 absent10 0 (by decide) (by decide) rfl rfl

def raw11 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
def keep11 (i : Nat) : Bool := [][i]?.getD false
theorem report_11 : FinalOnly 0 0 0 raw11 keep11 := by
  exact reachable 0 0 0 raw11 keep11 rfl
theorem width_11 : ∀p,ExactWidth 0 0 0 raw11 keep11 p ↔ 0≤p := by
  apply minimum report_11 0
  · intro i hi on s core
    omega
  · exact Or.inl rfl

def raw12 (i x : Nat) : Bool := ([[false, false], [false, false], [false, true], [true, false]][i]?.getD [])[x]?.getD false
def keep12 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem report_12 : FinalOnly 2 1 4 raw12 keep12 := by
  exact reachable 2 1 4 raw12 keep12 rfl
def groups12_0 (i x : Nat) : Bool := ([[false, true, false, false], [false, false, true, true]][i]?.getD [])[x]?.getD false
theorem row_12_0 : Row 2 1 4 raw12 keep12 2 0 2 groups12_0 := by
  exact check_row report_12 2 0 2 groups12_0 (by decide) rfl rfl
def rank12_0_0 (i : Nat) : Nat := [2, 3, 0, 1][i]?.getD 0
theorem foil_12_0_0 : Example 2 1 4 raw12 keep12 0 (groups12_0 0) rank12_0_0 := by
  exact example_rule (t:=2) (k:=1) (m:=4) (d:=raw12) (f:=keep12) (i:=0) (s:=(groups12_0 0)) ⟨report_12,by unfold ltN;decide,rfl⟩ (row_12_0.1 0 (by decide)).1 rank12_0_0 rfl
def test12_0_0_1 (i : Nat) : Bool := [false, false][i]?.getD false
theorem item_12_0_0_1 : PrivateTest 2 1 4 raw12 keep12 0 (groups12_0 0) 1 test12_0_0_1 := by
  exact exhibit 2 1 4 raw12 keep12 0 (groups12_0 0) 1 test12_0_0_1 (by decide) rfl rfl
def rank12_0_1 (i : Nat) : Nat := [1, 0, 2, 3][i]?.getD 0
theorem foil_12_0_1 : Example 2 1 4 raw12 keep12 0 (groups12_0 1) rank12_0_1 := by
  exact example_rule (t:=2) (k:=1) (m:=4) (d:=raw12) (f:=keep12) (i:=0) (s:=(groups12_0 1)) ⟨report_12,by unfold ltN;decide,rfl⟩ (row_12_0.1 1 (by decide)).1 rank12_0_1 rfl
def test12_0_1_2 (i : Nat) : Bool := [true, false][i]?.getD false
theorem item_12_0_1_2 : PrivateTest 2 1 4 raw12 keep12 0 (groups12_0 1) 2 test12_0_1_2 := by
  exact exhibit 2 1 4 raw12 keep12 0 (groups12_0 1) 2 test12_0_1_2 (by decide) rfl rfl
def test12_0_1_3 (i : Nat) : Bool := [false, true][i]?.getD false
theorem item_12_0_1_3 : PrivateTest 2 1 4 raw12 keep12 0 (groups12_0 1) 3 test12_0_1_3 := by
  exact exhibit 2 1 4 raw12 keep12 0 (groups12_0 1) 3 test12_0_1_3 (by decide) rfl rfl
theorem width_12 : ∀p,ExactWidth 2 1 4 raw12 keep12 p ↔ 2≤p := by
  apply minimum report_12 2
  · intro i hi on s core
    cases i
    case zero => obtain ⟨_,_,_,l⟩ := row_12_0.2 s core;exact l
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    cases i
    case zero => exact Bool.noConfusion (show false=true from on)
    rename_i i
    omega
  · exact Or.inr ⟨0,groups12_0 1,by decide,rfl,(row_12_0.1 1 (by decide)).1,rfl⟩
