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
