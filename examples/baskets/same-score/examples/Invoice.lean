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

def blue1 (i x : Nat) : Bool := ([[true, false], [false, true]][i]?.getD [])[x]?.getD false
theorem target_blue1 : FinalOnly 2 1 3 (Bill blue1) FirstOnly := by
  exact reachable 2 1 3 (Bill blue1) FirstOnly rfl
def rules_blue1 (i x : Nat) : Bool := ([[false, true, true]][i]?.getD [])[x]?.getD false
theorem book_blue1 : Row 2 1 3 (Bill blue1) FirstOnly 2 0 1 rules_blue1 := by
  exact check_row target_blue1 2 0 1 rules_blue1 (by decide) rfl (by decide +kernel)
def gold1 (i x : Nat) : Bool := ([[true, false], [false, true]][i]?.getD [])[x]?.getD false
theorem target_gold1 : FinalOnly 2 2 3 (Bill gold1) FirstOnly := by
  exact reachable 2 2 3 (Bill gold1) FirstOnly rfl
def rules_gold1 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem book_gold1 : Row 2 2 3 (Bill gold1) FirstOnly 2 0 0 rules_gold1 := by
  exact check_row target_gold1 2 0 0 rules_gold1 (by decide) rfl (by decide +kernel)
def map_blue_to_gold_1 (i : Nat) : Nat := [0, 0][i]?.getD 0
theorem move_blue_to_gold_1 : NoLoss 2 2 1 blue1 2 2 gold1 map_blue_to_gold_1 := by
  exact transfer 2 2 1 blue1 2 2 gold1 map_blue_to_gold_1 rfl
def trail_gold_to_blue_1 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
theorem move_gold_to_blue_1 : Lost 2 2 2 gold1 2 1 blue1 0 trail_gold_to_blue_1 := by
  exact counter 2 2 2 gold1 2 1 blue1 0 trail_gold_to_blue_1 (by decide +kernel) rfl rfl
theorem cell_1_0 : Tally 2 (cell 2 2 1 blue1 2 2 gold1 false false)=0 := by
  exact counted 2 2 1 blue1 2 2 gold1 false false 0 (by decide +kernel)
theorem cell_1_1 : Tally 2 (cell 2 2 1 blue1 2 2 gold1 true false)=0 := by
  exact counted 2 2 1 blue1 2 2 gold1 true false 0 (by decide +kernel)
theorem cell_1_2 : Tally 2 (cell 2 2 1 blue1 2 2 gold1 false true)=2 := by
  exact counted 2 2 1 blue1 2 2 gold1 false true 2 (by decide +kernel)
theorem cell_1_3 : Tally 2 (cell 2 2 1 blue1 2 2 gold1 true true)=4 := by
  exact counted 2 2 1 blue1 2 2 gold1 true true 4 (by decide +kernel)

def blue2 (i x : Nat) : Bool := ([[true, false], [false, true]][i]?.getD [])[x]?.getD false
theorem target_blue2 : FinalOnly 2 1 3 (Bill blue2) FirstOnly := by
  exact reachable 2 1 3 (Bill blue2) FirstOnly rfl
def rules_blue2 (i x : Nat) : Bool := ([[false, true, true]][i]?.getD [])[x]?.getD false
theorem book_blue2 : Row 2 1 3 (Bill blue2) FirstOnly 2 0 1 rules_blue2 := by
  exact check_row target_blue2 2 0 1 rules_blue2 (by decide) rfl (by decide +kernel)
def gold2 (i x : Nat) : Bool := ([[true, false], [false, true], [false, false]][i]?.getD [])[x]?.getD false
theorem target_gold2 : FinalOnly 3 1 3 (Bill gold2) FirstOnly := by
  exact reachable 3 1 3 (Bill gold2) FirstOnly rfl
def rules_gold2 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem book_gold2 : Row 3 1 3 (Bill gold2) FirstOnly 2 0 0 rules_gold2 := by
  exact check_row target_gold2 2 0 0 rules_gold2 (by decide) rfl (by decide +kernel)
def map_blue_to_gold_2 (i : Nat) : Nat := [0, 1][i]?.getD 0
theorem move_blue_to_gold_2 : NoLoss 2 2 1 blue2 3 1 gold2 map_blue_to_gold_2 := by
  exact transfer 2 2 1 blue2 3 1 gold2 map_blue_to_gold_2 rfl
def trail_gold_to_blue_2 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
theorem move_gold_to_blue_2 : Lost 2 3 1 gold2 2 1 blue2 2 trail_gold_to_blue_2 := by
  exact counter 2 3 1 gold2 2 1 blue2 2 trail_gold_to_blue_2 (by decide +kernel) rfl rfl
theorem cell_2_0 : Tally 2 (cell 2 2 1 blue2 3 1 gold2 false false)=0 := by
  exact counted 2 2 1 blue2 3 1 gold2 false false 0 (by decide +kernel)
theorem cell_2_1 : Tally 2 (cell 2 2 1 blue2 3 1 gold2 true false)=0 := by
  exact counted 2 2 1 blue2 3 1 gold2 true false 0 (by decide +kernel)
theorem cell_2_2 : Tally 2 (cell 2 2 1 blue2 3 1 gold2 false true)=2 := by
  exact counted 2 2 1 blue2 3 1 gold2 false true 2 (by decide +kernel)
theorem cell_2_3 : Tally 2 (cell 2 2 1 blue2 3 1 gold2 true true)=4 := by
  exact counted 2 2 1 blue2 3 1 gold2 true true 4 (by decide +kernel)

def blue3 (i x : Nat) : Bool := ([[true, false], [false, true]][i]?.getD [])[x]?.getD false
theorem target_blue3 : FinalOnly 2 1 3 (Bill blue3) FirstOnly := by
  exact reachable 2 1 3 (Bill blue3) FirstOnly rfl
def rules_blue3 (i x : Nat) : Bool := ([[false, true, true]][i]?.getD [])[x]?.getD false
theorem book_blue3 : Row 2 1 3 (Bill blue3) FirstOnly 2 0 1 rules_blue3 := by
  exact check_row target_blue3 2 0 1 rules_blue3 (by decide) rfl (by decide +kernel)
def gold3 (i x : Nat) : Bool := ([[false, true], [true, false]][i]?.getD [])[x]?.getD false
theorem target_gold3 : FinalOnly 2 1 3 (Bill gold3) FirstOnly := by
  exact reachable 2 1 3 (Bill gold3) FirstOnly rfl
def rules_gold3 (i x : Nat) : Bool := ([[false, true, true]][i]?.getD [])[x]?.getD false
theorem book_gold3 : Row 2 1 3 (Bill gold3) FirstOnly 2 0 1 rules_gold3 := by
  exact check_row target_gold3 2 0 1 rules_gold3 (by decide) rfl (by decide +kernel)
def map_blue_to_gold_3 (i : Nat) : Nat := [1, 0][i]?.getD 0
theorem move_blue_to_gold_3 : NoLoss 2 2 1 blue3 2 1 gold3 map_blue_to_gold_3 := by
  exact transfer 2 2 1 blue3 2 1 gold3 map_blue_to_gold_3 rfl
def map_gold_to_blue_3 (i : Nat) : Nat := [1, 0][i]?.getD 0
theorem move_gold_to_blue_3 : NoLoss 2 2 1 gold3 2 1 blue3 map_gold_to_blue_3 := by
  exact transfer 2 2 1 gold3 2 1 blue3 map_gold_to_blue_3 rfl
theorem cell_3_0 : Tally 2 (cell 2 2 1 blue3 2 1 gold3 false false)=2 := by
  exact counted 2 2 1 blue3 2 1 gold3 false false 2 (by decide +kernel)
theorem cell_3_1 : Tally 2 (cell 2 2 1 blue3 2 1 gold3 true false)=0 := by
  exact counted 2 2 1 blue3 2 1 gold3 true false 0 (by decide +kernel)
theorem cell_3_2 : Tally 2 (cell 2 2 1 blue3 2 1 gold3 false true)=0 := by
  exact counted 2 2 1 blue3 2 1 gold3 false true 0 (by decide +kernel)
theorem cell_3_3 : Tally 2 (cell 2 2 1 blue3 2 1 gold3 true true)=4 := by
  exact counted 2 2 1 blue3 2 1 gold3 true true 4 (by decide +kernel)

def blue4 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem target_blue4 : FinalOnly 0 0 1 (Bill blue4) FirstOnly := by
  exact reachable 0 0 1 (Bill blue4) FirstOnly rfl
def rules_blue4 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem book_blue4 : Row 0 0 1 (Bill blue4) FirstOnly 0 0 0 rules_blue4 := by
  exact check_row target_blue4 0 0 0 rules_blue4 (by decide) rfl (by decide +kernel)
def gold4 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem target_gold4 : FinalOnly 0 1 1 (Bill gold4) FirstOnly := by
  exact reachable 0 1 1 (Bill gold4) FirstOnly rfl
def rules_gold4 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem book_gold4 : Row 0 1 1 (Bill gold4) FirstOnly 0 0 0 rules_gold4 := by
  exact check_row target_gold4 0 0 0 rules_gold4 (by decide) rfl (by decide +kernel)
def map_blue_to_gold_4 (i : Nat) : Nat := [0][i]?.getD 0
theorem move_blue_to_gold_4 : NoLoss 0 0 0 blue4 0 1 gold4 map_blue_to_gold_4 := by
  exact transfer 0 0 0 blue4 0 1 gold4 map_blue_to_gold_4 rfl
def map_gold_to_blue_4 (i : Nat) : Nat := [0][i]?.getD 0
theorem move_gold_to_blue_4 : NoLoss 0 0 1 gold4 0 0 blue4 map_gold_to_blue_4 := by
  exact transfer 0 0 1 gold4 0 0 blue4 map_gold_to_blue_4 rfl
theorem cell_4_0 : Tally 0 (cell 0 0 0 blue4 0 1 gold4 false false)=0 := by
  exact counted 0 0 0 blue4 0 1 gold4 false false 0 (by decide +kernel)
theorem cell_4_1 : Tally 0 (cell 0 0 0 blue4 0 1 gold4 true false)=0 := by
  exact counted 0 0 0 blue4 0 1 gold4 true false 0 (by decide +kernel)
theorem cell_4_2 : Tally 0 (cell 0 0 0 blue4 0 1 gold4 false true)=0 := by
  exact counted 0 0 0 blue4 0 1 gold4 false true 0 (by decide +kernel)
theorem cell_4_3 : Tally 0 (cell 0 0 0 blue4 0 1 gold4 true true)=1 := by
  exact counted 0 0 0 blue4 0 1 gold4 true true 1 (by decide +kernel)

def blue5 (i x : Nat) : Bool := ([[false, true]][i]?.getD [])[x]?.getD false
theorem target_blue5 : FinalOnly 1 0 3 (Bill blue5) FirstOnly := by
  exact reachable 1 0 3 (Bill blue5) FirstOnly rfl
def rules_blue5 (i x : Nat) : Bool := ([[false, true, false], [false, false, true]][i]?.getD [])[x]?.getD false
theorem book_blue5 : Row 1 0 3 (Bill blue5) FirstOnly 2 0 2 rules_blue5 := by
  exact check_row target_blue5 2 0 2 rules_blue5 (by decide) rfl (by decide +kernel)
def gold5 (i x : Nat) : Bool := ([[false, true]][i]?.getD [])[x]?.getD false
theorem target_gold5 : FinalOnly 1 1 3 (Bill gold5) FirstOnly := by
  exact reachable 1 1 3 (Bill gold5) FirstOnly rfl
def rules_gold5 (i x : Nat) : Bool := ([[false, false, true]][i]?.getD [])[x]?.getD false
theorem book_gold5 : Row 1 1 3 (Bill gold5) FirstOnly 2 0 1 rules_gold5 := by
  exact check_row target_gold5 2 0 1 rules_gold5 (by decide) rfl (by decide +kernel)
def map_blue_to_gold_5 (i : Nat) : Nat := [0][i]?.getD 0
theorem move_blue_to_gold_5 : NoLoss 2 1 0 blue5 1 1 gold5 map_blue_to_gold_5 := by
  exact transfer 2 1 0 blue5 1 1 gold5 map_blue_to_gold_5 rfl
def trail_gold_to_blue_5 (i : Nat) : Nat := [2, 0, 1][i]?.getD 0
theorem move_gold_to_blue_5 : Lost 2 1 1 gold5 1 0 blue5 0 trail_gold_to_blue_5 := by
  exact counter 2 1 1 gold5 1 0 blue5 0 trail_gold_to_blue_5 (by decide +kernel) rfl rfl
theorem cell_5_0 : Tally 2 (cell 2 1 0 blue5 1 1 gold5 false false)=3 := by
  exact counted 2 1 0 blue5 1 1 gold5 false false 3 (by decide +kernel)
theorem cell_5_1 : Tally 2 (cell 2 1 0 blue5 1 1 gold5 true false)=0 := by
  exact counted 2 1 0 blue5 1 1 gold5 true false 0 (by decide +kernel)
theorem cell_5_2 : Tally 2 (cell 2 1 0 blue5 1 1 gold5 false true)=1 := by
  exact counted 2 1 0 blue5 1 1 gold5 false true 1 (by decide +kernel)
theorem cell_5_3 : Tally 2 (cell 2 1 0 blue5 1 1 gold5 true true)=2 := by
  exact counted 2 1 0 blue5 1 1 gold5 true true 2 (by decide +kernel)

def blue6 (i x : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true]][i]?.getD [])[x]?.getD false
theorem target_blue6 : FinalOnly 3 2 4 (Bill blue6) FirstOnly := by
  exact reachable 3 2 4 (Bill blue6) FirstOnly rfl
def rules_blue6 (i x : Nat) : Bool := ([[false, true, true, true]][i]?.getD [])[x]?.getD false
theorem book_blue6 : Row 3 2 4 (Bill blue6) FirstOnly 3 0 1 rules_blue6 := by
  exact check_row target_blue6 3 0 1 rules_blue6 (by decide) rfl (by decide +kernel)
def gold6 (i x : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true]][i]?.getD [])[x]?.getD false
theorem target_gold6 : FinalOnly 3 1 4 (Bill gold6) FirstOnly := by
  exact reachable 3 1 4 (Bill gold6) FirstOnly rfl
def rules_gold6 (i x : Nat) : Bool := ([[false, true, true, false], [false, true, false, true], [false, false, true, true]][i]?.getD [])[x]?.getD false
theorem book_gold6 : Row 3 1 4 (Bill gold6) FirstOnly 3 0 3 rules_gold6 := by
  exact check_row target_gold6 3 0 3 rules_gold6 (by decide) rfl (by decide +kernel)
def trail_blue_to_gold_6 (i : Nat) : Nat := [1, 0, 2, 3][i]?.getD 0
theorem move_blue_to_gold_6 : Lost 3 3 2 blue6 3 1 gold6 0 trail_blue_to_gold_6 := by
  exact counter 3 3 2 blue6 3 1 gold6 0 trail_blue_to_gold_6 (by decide +kernel) rfl rfl
def map_gold_to_blue_6 (i : Nat) : Nat := [0, 0, 1][i]?.getD 0
theorem move_gold_to_blue_6 : NoLoss 3 3 1 gold6 3 2 blue6 map_gold_to_blue_6 := by
  exact transfer 3 3 1 gold6 3 2 blue6 map_gold_to_blue_6 rfl
theorem cell_6_0 : Tally 3 (cell 3 3 2 blue6 3 1 gold6 false false)=6 := by
  exact counted 3 3 2 blue6 3 1 gold6 false false 6 (by decide +kernel)
theorem cell_6_1 : Tally 3 (cell 3 3 2 blue6 3 1 gold6 true false)=6 := by
  exact counted 3 3 2 blue6 3 1 gold6 true false 6 (by decide +kernel)
theorem cell_6_2 : Tally 3 (cell 3 3 2 blue6 3 1 gold6 false true)=0 := by
  exact counted 3 3 2 blue6 3 1 gold6 false true 0 (by decide +kernel)
theorem cell_6_3 : Tally 3 (cell 3 3 2 blue6 3 1 gold6 true true)=12 := by
  exact counted 3 3 2 blue6 3 1 gold6 true true 12 (by decide +kernel)

def blue7 (i x : Nat) : Bool := ([[true, false, false], [false, true, false], [false, false, true]][i]?.getD [])[x]?.getD false
theorem target_blue7 : FinalOnly 3 1 4 (Bill blue7) FirstOnly := by
  exact reachable 3 1 4 (Bill blue7) FirstOnly rfl
def rules_blue7 (i x : Nat) : Bool := ([[false, true, true, true]][i]?.getD [])[x]?.getD false
theorem book_blue7 : Row 3 1 4 (Bill blue7) FirstOnly 3 0 1 rules_blue7 := by
  exact check_row target_blue7 3 0 1 rules_blue7 (by decide) rfl (by decide +kernel)
def gold7 (i x : Nat) : Bool := ([[true, false, false], [false, true, false], [false, false, true]][i]?.getD [])[x]?.getD false
theorem target_gold7 : FinalOnly 3 2 4 (Bill gold7) FirstOnly := by
  exact reachable 3 2 4 (Bill gold7) FirstOnly rfl
def rules_gold7 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem book_gold7 : Row 3 2 4 (Bill gold7) FirstOnly 3 0 0 rules_gold7 := by
  exact check_row target_gold7 3 0 0 rules_gold7 (by decide) rfl (by decide +kernel)
def map_blue_to_gold_7 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
theorem move_blue_to_gold_7 : NoLoss 3 3 1 blue7 3 2 gold7 map_blue_to_gold_7 := by
  exact transfer 3 3 1 blue7 3 2 gold7 map_blue_to_gold_7 rfl
def trail_gold_to_blue_7 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
theorem move_gold_to_blue_7 : Lost 3 3 2 gold7 3 1 blue7 0 trail_gold_to_blue_7 := by
  exact counter 3 3 2 gold7 3 1 blue7 0 trail_gold_to_blue_7 (by decide +kernel) rfl rfl
theorem cell_7_0 : Tally 3 (cell 3 3 1 blue7 3 2 gold7 false false)=0 := by
  exact counted 3 3 1 blue7 3 2 gold7 false false 0 (by decide +kernel)
theorem cell_7_1 : Tally 3 (cell 3 3 1 blue7 3 2 gold7 true false)=0 := by
  exact counted 3 3 1 blue7 3 2 gold7 true false 0 (by decide +kernel)
theorem cell_7_2 : Tally 3 (cell 3 3 1 blue7 3 2 gold7 false true)=6 := by
  exact counted 3 3 1 blue7 3 2 gold7 false true 6 (by decide +kernel)
theorem cell_7_3 : Tally 3 (cell 3 3 1 blue7 3 2 gold7 true true)=18 := by
  exact counted 3 3 1 blue7 3 2 gold7 true true 18 (by decide +kernel)

def blue8 (i x : Nat) : Bool := ([[true, true], [true, false]][i]?.getD [])[x]?.getD false
theorem target_blue8 : FinalOnly 2 2 3 (Bill blue8) FirstOnly := by
  exact reachable 2 2 3 (Bill blue8) FirstOnly rfl
def rules_blue8 (i x : Nat) : Bool := ([[false, true, false]][i]?.getD [])[x]?.getD false
theorem book_blue8 : Row 2 2 3 (Bill blue8) FirstOnly 2 0 1 rules_blue8 := by
  exact check_row target_blue8 2 0 1 rules_blue8 (by decide) rfl (by decide +kernel)
def gold8 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem target_gold8 : FinalOnly 0 0 3 (Bill gold8) FirstOnly := by
  exact reachable 0 0 3 (Bill gold8) FirstOnly rfl
def rules_gold8 (i x : Nat) : Bool := ([[false, true, false], [false, false, true]][i]?.getD [])[x]?.getD false
theorem book_gold8 : Row 0 0 3 (Bill gold8) FirstOnly 2 0 2 rules_gold8 := by
  exact check_row target_gold8 2 0 2 rules_gold8 (by decide) rfl (by decide +kernel)
def trail_blue_to_gold_8 (i : Nat) : Nat := [1, 0, 2][i]?.getD 0
theorem move_blue_to_gold_8 : Lost 2 2 2 blue8 0 0 gold8 0 trail_blue_to_gold_8 := by
  exact counter 2 2 2 blue8 0 0 gold8 0 trail_blue_to_gold_8 (by decide +kernel) rfl rfl
def map_gold_to_blue_8 (i : Nat) : Nat := [0][i]?.getD 0
theorem move_gold_to_blue_8 : NoLoss 2 0 0 gold8 2 2 blue8 map_gold_to_blue_8 := by
  exact transfer 2 0 0 gold8 2 2 blue8 map_gold_to_blue_8 rfl
theorem cell_8_0 : Tally 2 (cell 2 2 2 blue8 0 0 gold8 false false)=3 := by
  exact counted 2 2 2 blue8 0 0 gold8 false false 3 (by decide +kernel)
theorem cell_8_1 : Tally 2 (cell 2 2 2 blue8 0 0 gold8 true false)=1 := by
  exact counted 2 2 2 blue8 0 0 gold8 true false 1 (by decide +kernel)
theorem cell_8_2 : Tally 2 (cell 2 2 2 blue8 0 0 gold8 false true)=0 := by
  exact counted 2 2 2 blue8 0 0 gold8 false true 0 (by decide +kernel)
theorem cell_8_3 : Tally 2 (cell 2 2 2 blue8 0 0 gold8 true true)=2 := by
  exact counted 2 2 2 blue8 0 0 gold8 true true 2 (by decide +kernel)

def blue9 (i x : Nat) : Bool := ([[true, false, true], [false, false, true], [false, false, true], [false, true, true]][i]?.getD [])[x]?.getD false
theorem target_blue9 : FinalOnly 4 2 4 (Bill blue9) FirstOnly := by
  exact reachable 4 2 4 (Bill blue9) FirstOnly rfl
def rules_blue9 (i x : Nat) : Bool := ([[false, false, false, true]][i]?.getD [])[x]?.getD false
theorem book_blue9 : Row 4 2 4 (Bill blue9) FirstOnly 3 0 1 rules_blue9 := by
  exact check_row target_blue9 3 0 1 rules_blue9 (by decide) rfl (by decide +kernel)
def gold9 (i x : Nat) : Bool := ([[true, false, true], [true, false, true], [false, true, true], [false, true, true]][i]?.getD [])[x]?.getD false
theorem target_gold9 : FinalOnly 4 2 4 (Bill gold9) FirstOnly := by
  exact reachable 4 2 4 (Bill gold9) FirstOnly rfl
def rules_gold9 (i x : Nat) : Bool := ([[false, false, false, true]][i]?.getD [])[x]?.getD false
theorem book_gold9 : Row 4 2 4 (Bill gold9) FirstOnly 3 0 1 rules_gold9 := by
  exact check_row target_gold9 3 0 1 rules_gold9 (by decide) rfl (by decide +kernel)
def map_blue_to_gold_9 (i : Nat) : Nat := [1, 1, 1, 1, 1, 1][i]?.getD 0
theorem move_blue_to_gold_9 : NoLoss 3 4 2 blue9 4 2 gold9 map_blue_to_gold_9 := by
  exact transfer 3 4 2 blue9 4 2 gold9 map_blue_to_gold_9 rfl
def map_gold_to_blue_9 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0][i]?.getD 0
theorem move_gold_to_blue_9 : NoLoss 3 4 2 gold9 4 2 blue9 map_gold_to_blue_9 := by
  exact transfer 3 4 2 gold9 4 2 blue9 map_gold_to_blue_9 rfl
theorem cell_9_0 : Tally 3 (cell 3 4 2 blue9 4 2 gold9 false false)=12 := by
  exact counted 3 4 2 blue9 4 2 gold9 false false 12 (by decide +kernel)
theorem cell_9_1 : Tally 3 (cell 3 4 2 blue9 4 2 gold9 true false)=0 := by
  exact counted 3 4 2 blue9 4 2 gold9 true false 0 (by decide +kernel)
theorem cell_9_2 : Tally 3 (cell 3 4 2 blue9 4 2 gold9 false true)=0 := by
  exact counted 3 4 2 blue9 4 2 gold9 false true 0 (by decide +kernel)
theorem cell_9_3 : Tally 3 (cell 3 4 2 blue9 4 2 gold9 true true)=12 := by
  exact counted 3 4 2 blue9 4 2 gold9 true true 12 (by decide +kernel)
