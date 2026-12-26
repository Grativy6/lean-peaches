import SameScore
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups SameScore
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


def checkedMap (m n q : Nat) (g c : Menu) (w : View) :=
  allTests n (fun i => lower (w i) q && FitsInside m (c (w i)) (g i))

def NoLoss (m t k : Nat) (d : Menu) (h l : Nat) (e : Menu) (w : View) :=
  Certificate m (Ways t k) (Rivals t k d) (Ways h l) (Rivals h l e) w ∧ Keeps m t k d h l e

theorem transfer (m t k : Nat) (d : Menu) (h l : Nat) (e : Menu) (w : View)
    (p : checkedMap m (Ways t k) (Ways h l) (Rivals t k d) (Rivals h l e) w=true) :
    NoLoss m t k d h l e w := by
  have c : Certificate m (Ways t k) (Rivals t k d) (Ways h l) (Rivals h l e) w := by
    intro i hi
    obtain ⟨b,y⟩ := (Bool.and_eq_true _ _).mp ((allTests_iff _ _).mp p i hi)
    exact ⟨show w i<Ways h l from of_decide_eq_true b,(inside_law _ _ _).mp y⟩
  exact ⟨c,(SameScore.bridge_law _ _ _ _ _ _ _).mpr ((map_law _ _ _ _ _).mpr ⟨w,c⟩)⟩

def clockOK (m : Nat) (w r : View) :=
  allTests m (fun j => sameN (w (r j)) j && sameN (r (w j)) j)
def Lost (m t k : Nat) (d : Menu) (h l : Nat) (e : Menu) (b : Nat) (w : View) :=
  let r := TryFirst m (Rivals t k d b)
  b<Ways t k ∧ Order (m+1) r ∧ (∀j,j<m+1 → w (r j)=j ∧ r (w j)=j) ∧
    Survives t k m d r ∧ ¬Survives h l m e r ∧ ¬Keeps m t k d h l e

theorem counter (m t k : Nat) (d : Menu) (h l : Nat) (e : Menu) (b : Nat) (w : View)
    (bound : b<Ways t k)
    (bad : Accepts (Ways h l) m (Rivals h l e) (Rivals t k d b)=false)
    (ok : clockOK (m+1) w (TryFirst m (Rivals t k d b))=true) :
    Lost m t k d h l e b w := by
  have old := (break_law m t k d h l e b bound).1
  have no := (break_law m t k d h l e b bound).2.mpr bad
  have ord := (SameScore.probe_law m (Rivals t k d b)).1
  refine ⟨bound,ord,?_,old,no,fun yes => no (yes _ ord old)⟩
  intro j hj
  obtain ⟨x,y⟩ := (Bool.and_eq_true _ _).mp ((allTests_iff _ _).mp ok j hj)
  exact ⟨of_decide_eq_true x,of_decide_eq_true y⟩

def answer (m t k : Nat) (d : Menu) (s : Mark) :=
  Accepts (Ways t k) m (Rivals t k d) s

def cell (m t k : Nat) (d : Menu) (h l : Nat) (e : Menu) (x y : Bool) (s : Mark) :=
  PayIf ((answer m t k d s == x) && (answer m h l e s == y))

private theorem local_answer (m t k : Nat) (d : Menu) (s u : Mark)
    (eq : ∀j,j<m → s j=u j) : answer m t k d s=answer m t k d u := by
  have go : ∀a b : Mark,(∀j,j<m → a j=b j) → answer m t k d a=true → answer m t k d b=true := by
    intro a b agree yes
    obtain ⟨i,l,v⟩ := (witness_law _ _ _ _).mp yes
    exact (witness_law _ _ _ _).mpr ⟨i,l,fun j hj y => Eq.trans (Eq.symm (agree j hj)) (v j hj y)⟩
  have iffPair : answer m t k d s=true ↔ answer m t k d u=true :=
    ⟨go s u eq,go u s (fun j l => (eq j l).symm)⟩
  cases a : answer m t k d s <;> cases b : answer m t k d u <;> simp_all

theorem counted (m t k : Nat) (d : Menu) (h l : Nat) (e : Menu) (x y : Bool) (v : Nat)
    (ok : Weighted m (cell m t k d h l e x y)=v) :
    Tally m (cell m t k d h l e x y)=v := by
  refine Eq.trans (weight_law m _ ?_) ok
  intro s u eq
  unfold cell eqN
  rw [local_answer m t k d s u eq,local_answer m h l e s u eq]

def blue0 (i x : Nat) : Bool := ([[true, true, false, false, true], [false, false, true, true, false], [false, true, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
theorem target_blue0 : FinalOnly 4 1 6 (Bill blue0) FirstOnly := by
  exact reachable 4 1 6 (Bill blue0) FirstOnly rfl
def rules_blue0 (i x : Nat) : Bool := ([[false, false, true, false, true, false], [false, true, false, true, true, false], [false, false, false, true, false, true], [false, false, false, false, true, true]][i]?.getD [])[x]?.getD false
theorem book_blue0 : Row 4 1 6 (Bill blue0) FirstOnly 5 0 4 rules_blue0 := by
  exact check_row target_blue0 5 0 4 rules_blue0 (by decide) rfl (by decide +kernel)
def gold0 (i x : Nat) : Bool := ([[false, true, true, true, false], [true, false, false, false, true], [false, true, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
theorem target_gold0 : FinalOnly 4 1 6 (Bill gold0) FirstOnly := by
  exact reachable 4 1 6 (Bill gold0) FirstOnly rfl
def rules_gold0 (i x : Nat) : Bool := ([[false, true, true, false, true, false], [false, true, false, true, true, false], [false, false, true, false, false, true], [false, false, false, true, false, true], [false, false, false, false, true, true]][i]?.getD [])[x]?.getD false
theorem book_gold0 : Row 4 1 6 (Bill gold0) FirstOnly 5 0 5 rules_gold0 := by
  exact check_row target_gold0 5 0 5 rules_gold0 (by decide) rfl (by decide +kernel)
def trail_blue_to_gold_0 (i : Nat) : Nat := [3, 4, 0, 1, 2, 5][i]?.getD 0
theorem move_blue_to_gold_0 : Lost 5 4 1 blue0 4 1 gold0 1 trail_blue_to_gold_0 := by
  exact counter 5 4 1 blue0 4 1 gold0 1 trail_blue_to_gold_0 (by decide +kernel) rfl rfl
def trail_gold_to_blue_0 (i : Nat) : Nat := [1, 5, 0, 2, 3, 4][i]?.getD 0
theorem move_gold_to_blue_0 : Lost 5 4 1 gold0 4 1 blue0 1 trail_gold_to_blue_0 := by
  exact counter 5 4 1 gold0 4 1 blue0 1 trail_gold_to_blue_0 (by decide +kernel) rfl rfl
theorem cell_0_0 : Tally 5 (cell 5 4 1 blue0 4 1 gold0 false false)=348 := by
  exact counted 5 4 1 blue0 4 1 gold0 false false 348 (by decide +kernel)
theorem cell_0_1 : Tally 5 (cell 5 4 1 blue0 4 1 gold0 true false)=24 := by
  exact counted 5 4 1 blue0 4 1 gold0 true false 24 (by decide +kernel)
theorem cell_0_2 : Tally 5 (cell 5 4 1 blue0 4 1 gold0 false true)=24 := by
  exact counted 5 4 1 blue0 4 1 gold0 false true 24 (by decide +kernel)
theorem cell_0_3 : Tally 5 (cell 5 4 1 blue0 4 1 gold0 true true)=324 := by
  exact counted 5 4 1 blue0 4 1 gold0 true true 324 (by decide +kernel)

def PerOrder (m t k : Nat) (d : Menu) (h l : Nat) (e : Menu)
    (w r : View) (x y : Bool) :=
  Order (m+1) r ∧ (∀j,j<m+1 → w (r j)=j ∧ r (w j)=j) ∧
  (Survives t k m d r ↔ x=true) ∧ (Survives h l m e r ↔ y=true)

theorem chosen (m t k : Nat) (d : Menu) (h l : Nat) (e : Menu) (w r : View) (x y : Bool)
    (fits : allTests (m+1) (fun j => lower (r j) (m+1))=true)
    (valid : clockOK (m+1) w r=true)
    (old : answer m t k d (Early r)=x) (newer : answer m h l e (Early r)=y) :
    PerOrder m t k d h l e w r x y := by
  have eq : ∀j,j<m+1 → w (r j)=j ∧ r (w j)=j := by
    intro j l
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp ((allTests_iff _ _).mp valid j l)
    exact ⟨of_decide_eq_true a,of_decide_eq_true b⟩
  have ord : Order (m+1) r := by
    refine ⟨fun j l => show r j<m+1 from of_decide_eq_true ((allTests_iff _ _).mp fits j l),?_⟩
    intro i j hi hj p
    exact Eq.trans (eq _ hi).1.symm ((congrArg w p).trans (eq _ hj).1)
  subst x;subst y
  exact ⟨ord,eq,SameScore.decision_law _ _ _ _ _ ord,SameScore.decision_law _ _ _ _ _ ord⟩
def selected (i : Nat) : Nat := [3, 4, 0, 1, 2, 5][i]?.getD 0
def clock (i : Nat) : Nat := [2, 3, 4, 0, 1, 5][i]?.getD 0
theorem selected_order : PerOrder 5 4 1 blue0 4 1 gold0 selected clock true false := by
  exact chosen 5 4 1 blue0 4 1 gold0 selected clock true false rfl rfl rfl rfl
