import BatchChange
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore Overcount EditPrice BatchChange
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

def pairs (k : Nat) (s : Mark) (p : Nat → Nat → Bool) :=
  allTests k (fun i => allTests k (fun j => !(s i && s j && !(sameN i j)) || p i j))

private theorem pairs_ok {k s p} (yes : pairs k s p=true) {i j} (h : PairIn k s i j) : p i j=true := by
  obtain ⟨a,b,c,e,f⟩ := h
  have z := (allTests_iff _ _).mp ((allTests_iff _ _).mp yes i a) j b
  change i≠j at c;change s i=true at e;change s j=true at f
  simpa [sameN,c,e,f] using z

def shape (k m : Nat) (d : Menu) (s : Mark) :=
  Twice k s && (FitsInside k (Failed m d (Together k d s)) s &&
    pairs k s (fun i j => FitsInside m (Together k d s) (Joins d i j)))

private theorem shape_ok {k m d s} (h : shape k m d s=true) : First k m d s := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨e,f⟩ := (Bool.and_eq_true _ _).mp b
  apply (first_law _ _ _ _).mpr
  exact ⟨(BatchChange.pair_law _ _).mp a,(inside_law _ _ _).mp e,
    fun _ _ p => (inside_law _ _ _).mp (pairs_ok f p)⟩

def rowsOK (k m : Nat) (d : Menu) (t : Mark) (n : Nat) (v : Menu) :=
  allTests n (fun i => shape k m d (v i) && FitsInside k (v i) t) &&
    pairs n AllOn (fun i j => !FitsInside k (v i) (v j))
def covering (k m : Nat) (d : Menu) (t : Mark) (n : Nat) (v : Menu) :=
  pairs k t (fun i j =>
    let f := Failed m d (Joins d i j)
    !FitsInside k f t || oneTest n (fun r => FitsInside k (v r) f))

def TableClaim (k m : Nat) (d : Menu) (t : Mark) (n : Nat) (v : Menu) :=
  (∀ i,i<n → First k m d (v i) ∧ EveryQuote.Sub k (v i) t) ∧
  Irredundant n k v ∧
  (∀ a, EveryQuote.Sub k a t → (Interaction k m d a ↔ ∃i,i<n ∧ EveryQuote.Sub k (v i) a)) ∧
  (∀ a, EveryQuote.Sub k a t → First k m d a → ∃i,i<n ∧ EqualOn k (v i) a)

theorem certifyTable (k m : Nat) (d : Menu) (t : Mark) (n : Nat) (v : Menu)
    (check : rowsOK k m d t n v=true) (cover : covering k m d t n v=true) :
    TableClaim k m d t n v := by
  obtain ⟨checkRows,apart⟩ := (Bool.and_eq_true _ _).mp check
  have good : ∀i,i<n → First k m d (v i) ∧ EveryQuote.Sub k (v i) t := by
    intro i l
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp ((allTests_iff _ _).mp checkRows i l)
    exact ⟨shape_ok a,(inside_law _ _ _).mp b⟩
  have map : ∀a, EveryQuote.Sub k a t → (Interaction k m d a ↔ ∃i,i<n ∧ EveryQuote.Sub k (v i) a) := by
    intro a sub
    constructor
    · intro w
      obtain ⟨i,j,⟨l,g,ne,r,b⟩,route⟩ := (pair_test_law _ _ _ _).mp w
      have q := pairs_ok (p:=fun x y => !FitsInside k (Failed m d (Joins d x y)) t ||
        oneTest n (fun z => FitsInside k (v z) (Failed m d (Joins d x y)))) (k:=k) (s:=t)
        cover (i:=i) (j:=j) ⟨l,g,ne,sub _ l r,sub _ g b⟩
      have z : FitsInside k (Failed m d (Joins d i j)) t=true :=
        (inside_law _ _ _).mpr (fun x h p => sub x h (route x h p))
      rw [z] at q
      obtain ⟨c,h,yes⟩ := oneTest_sound n (fun c => FitsInside k (v c) (Failed m d (Joins d i j))) q
      exact ⟨c,h,fun x lx p => route x lx ((inside_law _ _ _).mp yes x lx p)⟩
    · rintro ⟨i,l,h⟩
      obtain ⟨u,p,f⟩ := (good i l).1.1
      exact ⟨u,fun x g y => h x g (p x g y),f⟩
  refine ⟨good,?_,map,?_⟩
  · intro i j l g h
    by_cases e : i=j
    · exact e
    · have b := pairs_ok (k:=n) (s:=AllOn) (p:=fun i j => !FitsInside k (v i) (v j)) apart
        (i:=i) (j:=j) ⟨l,g,e,rfl,rfl⟩
      have y : FitsInside k (v i) (v j)=true := (inside_law _ _ _).mpr h
      simp [y] at b
  · intro a s h
    obtain ⟨i,l,u⟩ := (map a s).mp h.1
    have back : EveryQuote.Sub k a (v i) := by
      apply Classical.byContradiction
      exact fun no => h.2 _ ⟨u,no⟩ (good i l).1.1
    exact ⟨i,l,fun j r => Bool.eq_iff_iff.mpr ⟨u j r,back j r⟩⟩

def kept (k m : Nat) (d : Menu) (t : Mark) (e : Mark) :=
  PayIf (FitsInside k (Failed m d (Opposite e)) t)

private theorem kept_scope (k m d t) : Scope m (kept k m d t) := by
  intro s u h
  have e : Failed m d (Opposite s)=Failed m d (Opposite u) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    have a : Failed m d (Opposite s) i=true ↔ EveryQuote.Sub m (d i) (Opposite s) := fail_law _ _ _ _
    have b : Failed m d (Opposite u) i=true ↔ EveryQuote.Sub m (d i) (Opposite u) := fail_law _ _ _ _
    rw [a,b]
    exact ⟨fun f j l y => Eq.trans (congrArg notB (Eq.symm (h j l))) (f j l y),
      fun f j l y => Eq.trans (congrArg notB (h j l)) (f j l y)⟩
  unfold eqN kept;rw [e]

def PriceClaim (k m : Nat) (d : Menu) (t : Mark) (old singles extra now : Nat) :=
  Tally m (kept k m d (fun _ => false))=old ∧ Tally m (kept k m d t)=now ∧
  SeparateCost k m d t=singles ∧ ExtraCost k m d t=extra ∧
  Batch k m d t=singles+extra ∧ old+(singles+extra)=now

theorem certifyPrice (k m : Nat) (d : Menu) (t : Mark) (old singles extra now : Nat)
    (a : Weighted m (kept k m d (fun _ => false))=old)
    (b : Weighted m (kept k m d t)=now)
    (c : Weighted m (Gain k m d t)=singles+extra)
    (e : Weighted m (Excess k m d t)=extra)
    (q : old+(singles+extra)=now) :
    PriceClaim k m d t old singles extra now := by
  have g : Batch k m d t=singles+extra := Eq.trans (BatchChange.weight_law k m d t).1 c
  have x : ExtraCost k m d t=extra := Eq.trans (BatchChange.weight_law k m d t).2 e
  have l : Batch k m d t=SeparateCost k m d t+ExtraCost k m d t := ledger_law _ _ _ _
  exact ⟨Eq.trans (SameScore.weight_law m _ (kept_scope _ _ _ _)) a,
    Eq.trans (SameScore.weight_law m _ (kept_scope _ _ _ _)) b,by omega,x,g,q⟩

def clocks (m : Nat) (w r : View) :=
  allTests m (fun j => lower (r j) m && (sameN (w (r j)) j && sameN (r (w j)) j))

def CaseClaim (k m : Nat) (d : Menu) (t : Mark) (w r : View) (u f : Mark) (old now extra : Bool) :=
  Order (m+1) r ∧ (∀j,j<m+1 → w (r j)=j ∧ r (w j)=j) ∧
  EqualOn m u (Opposite (Early r)) ∧ EqualOn k f (Failed m d u) ∧
  (Passed k m d (fun _ => false) u ↔ old=true) ∧ (Passed k m d t u ↔ now=true) ∧
  (Beyond k t (Failed m d u)=true ↔ extra=true)

theorem certifyCase (k m : Nat) (d : Menu) (t : Mark) (w r : View) (u f : Mark) (old now extra : Bool)
    (clock : clocks (m+1) w r=true)
    (marks : allTests m (fun j => u j == Opposite (Early r) j)=true)
    (lines : allTests k (fun i => f i == Failed m d u i)=true)
    (a : FitsInside k (Failed m d u) (fun _ => false)=old)
    (b : FitsInside k (Failed m d u) t=now)
    (x : Beyond k t (Failed m d u)=extra) :
    CaseClaim k m d t w r u f old now extra := by
  have inv : ∀j,j<m+1 → r j<m+1 ∧ w (r j)=j ∧ r (w j)=j := by
    intro j l
    have z := (allTests_iff _ _).mp clock _ l
    simp only [Bool.and_eq_true,sameN,lower] at z
    exact ⟨of_decide_eq_true z.1,of_decide_eq_true z.2.1,of_decide_eq_true z.2.2⟩

  refine ⟨⟨fun j l => (inv _ l).1,?_⟩,fun j l => (inv _ l).2,
    fun j l => eq_of_beq ((allTests_iff _ _).mp marks j l),
    fun j l => eq_of_beq ((allTests_iff _ _).mp lines j l),?_,?_,?_⟩
  · intro i j hi hj e
    exact Eq.trans (inv _ hi).2.1.symm ((congrArg w e).trans (inv _ hj).2.1)
  · rw [← a];exact (inside_law _ _ _).symm
  · rw [← b];exact (inside_law _ _ _).symm
  · rw [x]

theorem noSurprise {k m d t old singles now} (p : PriceClaim k m d t old singles 0 now) :
    Additive k m d t :=
  Eq.trans p.2.2.2.2.1 p.2.2.1.symm

theorem firstHere (k m d t) (p : shape k m d t=true) : First k m d t :=
  shape_ok p

theorem earlier {k m d t n v} (h : TableClaim k m d t (n+1) v)
    (e : FitsInside k t (v 0)=false) :
    First k m d (v 0) ∧ Proper k (v 0) t ∧ Interaction k m d t ∧ ¬First k m d t := by
  obtain ⟨q,l⟩ := h.1 0 (Nat.zero_lt_succ _)
  have s : Proper k (v 0) t :=
    ⟨l,fun b => Bool.noConfusion (e.symm.trans ((inside_law _ _ _).mpr b))⟩
  exact ⟨q,s,(h.2.2.1 t (fun _ _ y => y)).mpr ⟨0,Nat.zero_lt_succ _,l⟩,fun b => b.2 _ s q.1⟩

def lines0 (i x : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true]][i]?.getD [])[x]?.getD false
def cut0 (i : Nat) : Bool := [true, true, true][i]?.getD false
def roots0 (i x : Nat) : Bool := ([[true, true, true]][i]?.getD [])[x]?.getD false
theorem price_0 : PriceClaim 3 3 lines0 cut0 12 6 6 24 := by
  exact certifyPrice 3 3 lines0 cut0 12 6 6 24 rfl rfl rfl rfl rfl
theorem list_0 : TableClaim 3 3 lines0 cut0 1 roots0 := by
  exact certifyTable 3 3 lines0 cut0 1 roots0 rfl rfl
theorem class_0 : First 3 3 lines0 cut0 := by
  exact firstHere 3 3 lines0 cut0 rfl
def word0_0 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
def clock0_0 (i : Nat) : Nat := [0, 1, 2, 3][i]?.getD 0
def late0_0 (i : Nat) : Bool := [true, true, true][i]?.getD false
def failed0_0 (i : Nat) : Bool := [true, true, true][i]?.getD false
theorem path_0_0 : CaseClaim 3 3 lines0 cut0 word0_0 clock0_0 late0_0 failed0_0 false true true := by
  exact certifyCase 3 3 lines0 cut0 word0_0 clock0_0 late0_0 failed0_0 false true true rfl rfl rfl rfl rfl rfl
def word0_1 (i : Nat) : Nat := [1, 0, 3, 2][i]?.getD 0
def clock0_1 (i : Nat) : Nat := [1, 0, 3, 2][i]?.getD 0
def late0_1 (i : Nat) : Bool := [false, true, true][i]?.getD false
def failed0_1 (i : Nat) : Bool := [false, false, true][i]?.getD false
theorem path_0_1 : CaseClaim 3 3 lines0 cut0 word0_1 clock0_1 late0_1 failed0_1 false true false := by
  exact certifyCase 3 3 lines0 cut0 word0_1 clock0_1 late0_1 failed0_1 false true false rfl rfl rfl rfl rfl rfl

def lines1 (i x : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true]][i]?.getD [])[x]?.getD false
def cut1 (i : Nat) : Bool := [true, true, false][i]?.getD false
def roots1 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem price_1 : PriceClaim 3 3 lines1 cut1 12 4 0 16 := by
  exact certifyPrice 3 3 lines1 cut1 12 4 0 16 rfl rfl rfl rfl rfl
theorem list_1 : TableClaim 3 3 lines1 cut1 0 roots1 := by
  exact certifyTable 3 3 lines1 cut1 0 roots1 rfl rfl
theorem class_1 : Additive 3 3 lines1 cut1 := by
  exact noSurprise price_1
def word1_0 (i : Nat) : Nat := [0, 2, 3, 1][i]?.getD 0
def clock1_0 (i : Nat) : Nat := [0, 3, 1, 2][i]?.getD 0
def late1_0 (i : Nat) : Bool := [true, true, true][i]?.getD false
def failed1_0 (i : Nat) : Bool := [true, true, true][i]?.getD false
theorem path_1_0 : CaseClaim 3 3 lines1 cut1 word1_0 clock1_0 late1_0 failed1_0 false false false := by
  exact certifyCase 3 3 lines1 cut1 word1_0 clock1_0 late1_0 failed1_0 false false false rfl rfl rfl rfl rfl rfl

def lines2 (i x : Nat) : Bool := ([[false, true, false, true, false], [true, false, true, true, false], [false, false, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
def cut2 (i : Nat) : Bool := [true, true, true, true][i]?.getD false
def roots2 (i x : Nat) : Bool := ([[true, true, false, false], [true, false, false, true], [false, false, true, true]][i]?.getD [])[x]?.getD false
theorem price_2 : PriceClaim 4 5 lines2 cut2 348 132 240 720 := by
  exact certifyPrice 4 5 lines2 cut2 348 132 240 720 rfl rfl rfl rfl rfl
theorem list_2 : TableClaim 4 5 lines2 cut2 3 roots2 := by
  exact certifyTable 4 5 lines2 cut2 3 roots2 rfl rfl
theorem class_2 : First 4 5 lines2 (roots2 0) ∧ Proper 4 (roots2 0) cut2 ∧ Interaction 4 5 lines2 cut2 ∧ ¬First 4 5 lines2 cut2 := by
  exact earlier list_2 rfl
def word2_0 (i : Nat) : Nat := [5, 0, 1, 2, 3, 4][i]?.getD 0
def clock2_0 (i : Nat) : Nat := [1, 2, 3, 4, 5, 0][i]?.getD 0
def late2_0 (i : Nat) : Bool := [true, true, true, true, false][i]?.getD false
def failed2_0 (i : Nat) : Bool := [true, true, false, false][i]?.getD false
theorem path_2_0 : CaseClaim 4 5 lines2 cut2 word2_0 clock2_0 late2_0 failed2_0 false true true := by
  exact certifyCase 4 5 lines2 cut2 word2_0 clock2_0 late2_0 failed2_0 false true true rfl rfl rfl rfl rfl rfl
def word2_1 (i : Nat) : Nat := [4, 0, 1, 2, 3, 5][i]?.getD 0
def clock2_1 (i : Nat) : Nat := [1, 2, 3, 4, 0, 5][i]?.getD 0
def late2_1 (i : Nat) : Bool := [true, true, true, false, true][i]?.getD false
def failed2_1 (i : Nat) : Bool := [false, false, true, false][i]?.getD false
theorem path_2_1 : CaseClaim 4 5 lines2 cut2 word2_1 clock2_1 late2_1 failed2_1 false true false := by
  exact certifyCase 4 5 lines2 cut2 word2_1 clock2_1 late2_1 failed2_1 false true false rfl rfl rfl rfl rfl rfl

def lines3 (i x : Nat) : Bool := ([[true, true, false, true, false], [true, false, true, true, false], [false, true, false, false, true], [false, false, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
def cut3 (i : Nat) : Bool := [true, true, true, true, true][i]?.getD false
def roots3 (i x : Nat) : Bool := ([[true, true, false, false, false], [false, false, true, true, false], [false, false, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
theorem price_3 : PriceClaim 5 5 lines3 cut3 348 96 276 720 := by
  exact certifyPrice 5 5 lines3 cut3 348 96 276 720 rfl rfl rfl rfl rfl
theorem list_3 : TableClaim 5 5 lines3 cut3 4 roots3 := by
  exact certifyTable 5 5 lines3 cut3 4 roots3 rfl rfl
theorem class_3 : First 5 5 lines3 (roots3 0) ∧ Proper 5 (roots3 0) cut3 ∧ Interaction 5 5 lines3 cut3 ∧ ¬First 5 5 lines3 cut3 := by
  exact earlier list_3 rfl
def word3_0 (i : Nat) : Nat := [5, 0, 1, 2, 3, 4][i]?.getD 0
def clock3_0 (i : Nat) : Nat := [1, 2, 3, 4, 5, 0][i]?.getD 0
def late3_0 (i : Nat) : Bool := [true, true, true, true, false][i]?.getD false
def failed3_0 (i : Nat) : Bool := [true, true, false, false, false][i]?.getD false
theorem path_3_0 : CaseClaim 5 5 lines3 cut3 word3_0 clock3_0 late3_0 failed3_0 false true true := by
  exact certifyCase 5 5 lines3 cut3 word3_0 clock3_0 late3_0 failed3_0 false true true rfl rfl rfl rfl rfl rfl
def word3_1 (i : Nat) : Nat := [1, 2, 3, 4, 5, 0][i]?.getD 0
def clock3_1 (i : Nat) : Nat := [5, 0, 1, 2, 3, 4][i]?.getD 0
def late3_1 (i : Nat) : Bool := [false, false, false, false, false][i]?.getD false
def failed3_1 (i : Nat) : Bool := [false, false, false, false, false][i]?.getD false
theorem path_3_1 : CaseClaim 5 5 lines3 cut3 word3_1 clock3_1 late3_1 failed3_1 true true false := by
  exact certifyCase 5 5 lines3 cut3 word3_1 clock3_1 late3_1 failed3_1 true true false rfl rfl rfl rfl rfl rfl

def lines4 (i x : Nat) : Bool := ([[true, false, false], [false, true, false], [false, false, true]][i]?.getD [])[x]?.getD false
def cut4 (i : Nat) : Bool := [true, true, true][i]?.getD false
def roots4 (i x : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true]][i]?.getD [])[x]?.getD false
theorem price_4 : PriceClaim 3 3 lines4 cut4 6 6 12 24 := by
  exact certifyPrice 3 3 lines4 cut4 6 6 12 24 rfl rfl rfl rfl rfl
theorem list_4 : TableClaim 3 3 lines4 cut4 3 roots4 := by
  exact certifyTable 3 3 lines4 cut4 3 roots4 rfl rfl
theorem class_4 : First 3 3 lines4 (roots4 0) ∧ Proper 3 (roots4 0) cut4 ∧ Interaction 3 3 lines4 cut4 ∧ ¬First 3 3 lines4 cut4 := by
  exact earlier list_4 rfl
def word4_0 (i : Nat) : Nat := [3, 0, 1, 2][i]?.getD 0
def clock4_0 (i : Nat) : Nat := [1, 2, 3, 0][i]?.getD 0
def late4_0 (i : Nat) : Bool := [true, true, false][i]?.getD false
def failed4_0 (i : Nat) : Bool := [true, true, false][i]?.getD false
theorem path_4_0 : CaseClaim 3 3 lines4 cut4 word4_0 clock4_0 late4_0 failed4_0 false true true := by
  exact certifyCase 3 3 lines4 cut4 word4_0 clock4_0 late4_0 failed4_0 false true true rfl rfl rfl rfl rfl rfl
def word4_1 (i : Nat) : Nat := [3, 0, 1, 2][i]?.getD 0
def clock4_1 (i : Nat) : Nat := [1, 2, 3, 0][i]?.getD 0
def late4_1 (i : Nat) : Bool := [true, true, false][i]?.getD false
def failed4_1 (i : Nat) : Bool := [true, true, false][i]?.getD false
theorem path_4_1 : CaseClaim 3 3 lines4 cut4 word4_1 clock4_1 late4_1 failed4_1 false true true := by
  exact certifyCase 3 3 lines4 cut4 word4_1 clock4_1 late4_1 failed4_1 false true true rfl rfl rfl rfl rfl rfl

def lines5 (i x : Nat) : Bool := ([[true], [true]][i]?.getD [])[x]?.getD false
def cut5 (i : Nat) : Bool := [true, true][i]?.getD false
def roots5 (i x : Nat) : Bool := ([[true, true]][i]?.getD [])[x]?.getD false
theorem price_5 : PriceClaim 2 1 lines5 cut5 1 0 1 2 := by
  exact certifyPrice 2 1 lines5 cut5 1 0 1 2 rfl rfl rfl rfl rfl
theorem list_5 : TableClaim 2 1 lines5 cut5 1 roots5 := by
  exact certifyTable 2 1 lines5 cut5 1 roots5 rfl rfl
theorem class_5 : First 2 1 lines5 cut5 := by
  exact firstHere 2 1 lines5 cut5 rfl
def word5_0 (i : Nat) : Nat := [0, 1][i]?.getD 0
def clock5_0 (i : Nat) : Nat := [0, 1][i]?.getD 0
def late5_0 (i : Nat) : Bool := [true][i]?.getD false
def failed5_0 (i : Nat) : Bool := [true, true][i]?.getD false
theorem path_5_0 : CaseClaim 2 1 lines5 cut5 word5_0 clock5_0 late5_0 failed5_0 false true true := by
  exact certifyCase 2 1 lines5 cut5 word5_0 clock5_0 late5_0 failed5_0 false true true rfl rfl rfl rfl rfl rfl

def lines6 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
def cut6 (i : Nat) : Bool := [][i]?.getD false
def roots6 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem price_6 : PriceClaim 0 0 lines6 cut6 1 0 0 1 := by
  exact certifyPrice 0 0 lines6 cut6 1 0 0 1 rfl rfl rfl rfl rfl
theorem list_6 : TableClaim 0 0 lines6 cut6 0 roots6 := by
  exact certifyTable 0 0 lines6 cut6 0 roots6 rfl rfl
theorem class_6 : Additive 0 0 lines6 cut6 := by
  exact noSurprise price_6
def word6_0 (i : Nat) : Nat := [0][i]?.getD 0
def clock6_0 (i : Nat) : Nat := [0][i]?.getD 0
def late6_0 (i : Nat) : Bool := [][i]?.getD false
def failed6_0 (i : Nat) : Bool := [][i]?.getD false
theorem path_6_0 : CaseClaim 0 0 lines6 cut6 word6_0 clock6_0 late6_0 failed6_0 true true false := by
  exact certifyCase 0 0 lines6 cut6 word6_0 clock6_0 late6_0 failed6_0 true true false rfl rfl rfl rfl rfl rfl

def lines7 (i x : Nat) : Bool := ([[]][i]?.getD [])[x]?.getD false
def cut7 (i : Nat) : Bool := [true][i]?.getD false
def roots7 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem price_7 : PriceClaim 1 0 lines7 cut7 0 1 0 1 := by
  exact certifyPrice 1 0 lines7 cut7 0 1 0 1 rfl rfl rfl rfl rfl
theorem list_7 : TableClaim 1 0 lines7 cut7 0 roots7 := by
  exact certifyTable 1 0 lines7 cut7 0 roots7 rfl rfl
theorem class_7 : Additive 1 0 lines7 cut7 := by
  exact noSurprise price_7
def word7_0 (i : Nat) : Nat := [0][i]?.getD 0
def clock7_0 (i : Nat) : Nat := [0][i]?.getD 0
def late7_0 (i : Nat) : Bool := [][i]?.getD false
def failed7_0 (i : Nat) : Bool := [true][i]?.getD false
theorem path_7_0 : CaseClaim 1 0 lines7 cut7 word7_0 clock7_0 late7_0 failed7_0 false true false := by
  exact certifyCase 1 0 lines7 cut7 word7_0 clock7_0 late7_0 failed7_0 false true false rfl rfl rfl rfl rfl rfl

def lines8 (i x : Nat) : Bool := ([[true, true, true, false], [true, true, false, true], [true, false, true, true], [false, true, true, true]][i]?.getD [])[x]?.getD false
def cut8 (i : Nat) : Bool := [true, true, true, true][i]?.getD false
def roots8 (i x : Nat) : Bool := ([[true, true, true, true]][i]?.getD [])[x]?.getD false
theorem price_8 : PriceClaim 4 4 lines8 cut8 72 24 24 120 := by
  exact certifyPrice 4 4 lines8 cut8 72 24 24 120 rfl rfl rfl rfl rfl
theorem list_8 : TableClaim 4 4 lines8 cut8 1 roots8 := by
  exact certifyTable 4 4 lines8 cut8 1 roots8 rfl rfl
theorem class_8 : First 4 4 lines8 cut8 := by
  exact firstHere 4 4 lines8 cut8 rfl
def word8_0 (i : Nat) : Nat := [0, 1, 2, 3, 4][i]?.getD 0
def clock8_0 (i : Nat) : Nat := [0, 1, 2, 3, 4][i]?.getD 0
def late8_0 (i : Nat) : Bool := [true, true, true, true][i]?.getD false
def failed8_0 (i : Nat) : Bool := [true, true, true, true][i]?.getD false
theorem path_8_0 : CaseClaim 4 4 lines8 cut8 word8_0 clock8_0 late8_0 failed8_0 false true true := by
  exact certifyCase 4 4 lines8 cut8 word8_0 clock8_0 late8_0 failed8_0 false true true rfl rfl rfl rfl rfl rfl
def word8_1 (i : Nat) : Nat := [0, 1, 2, 3, 4][i]?.getD 0
def clock8_1 (i : Nat) : Nat := [0, 1, 2, 3, 4][i]?.getD 0
def late8_1 (i : Nat) : Bool := [true, true, true, true][i]?.getD false
def failed8_1 (i : Nat) : Bool := [true, true, true, true][i]?.getD false
theorem path_8_1 : CaseClaim 4 4 lines8 cut8 word8_1 clock8_1 late8_1 failed8_1 false true true := by
  exact certifyCase 4 4 lines8 cut8 word8_1 clock8_1 late8_1 failed8_1 false true true rfl rfl rfl rfl rfl rfl

def lines9 (i x : Nat) : Bool := ([[true, false], [true, true], [false, true]][i]?.getD [])[x]?.getD false
def cut9 (i : Nat) : Bool := [true, true, false][i]?.getD false
def roots9 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
theorem price_9 : PriceClaim 3 2 lines9 cut9 2 1 0 3 := by
  exact certifyPrice 3 2 lines9 cut9 2 1 0 3 rfl rfl rfl rfl rfl
theorem list_9 : TableClaim 3 2 lines9 cut9 0 roots9 := by
  exact certifyTable 3 2 lines9 cut9 0 roots9 rfl rfl
theorem class_9 : Additive 3 2 lines9 cut9 := by
  exact noSurprise price_9
def word9_0 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def clock9_0 (i : Nat) : Nat := [0, 1, 2][i]?.getD 0
def late9_0 (i : Nat) : Bool := [true, true][i]?.getD false
def failed9_0 (i : Nat) : Bool := [true, true, true][i]?.getD false
theorem path_9_0 : CaseClaim 3 2 lines9 cut9 word9_0 clock9_0 late9_0 failed9_0 false false false := by
  exact certifyCase 3 2 lines9 cut9 word9_0 clock9_0 late9_0 failed9_0 false false false rfl rfl rfl rfl rfl rfl

def lines10 (i x : Nat) : Bool := ([[], [], []][i]?.getD [])[x]?.getD false
def cut10 (i : Nat) : Bool := [true, true, true][i]?.getD false
def roots10 (i x : Nat) : Bool := ([[true, true, true]][i]?.getD [])[x]?.getD false
theorem price_10 : PriceClaim 3 0 lines10 cut10 0 0 1 1 := by
  exact certifyPrice 3 0 lines10 cut10 0 0 1 1 rfl rfl rfl rfl rfl
theorem list_10 : TableClaim 3 0 lines10 cut10 1 roots10 := by
  exact certifyTable 3 0 lines10 cut10 1 roots10 rfl rfl
theorem class_10 : First 3 0 lines10 cut10 := by
  exact firstHere 3 0 lines10 cut10 rfl
def word10_0 (i : Nat) : Nat := [0][i]?.getD 0
def clock10_0 (i : Nat) : Nat := [0][i]?.getD 0
def late10_0 (i : Nat) : Bool := [][i]?.getD false
def failed10_0 (i : Nat) : Bool := [true, true, true][i]?.getD false
theorem path_10_0 : CaseClaim 3 0 lines10 cut10 word10_0 clock10_0 late10_0 failed10_0 false true true := by
  exact certifyCase 3 0 lines10 cut10 word10_0 clock10_0 late10_0 failed10_0 false true true rfl rfl rfl rfl rfl rfl

def lines11 (i x : Nat) : Bool := ([[true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false], [false, false, false, true, false], [false, false, false, false, true], [true, true, false, false, false], [true, false, true, false, false], [false, true, true, false, false]][i]?.getD [])[x]?.getD false
def cut11 (i : Nat) : Bool := [true, true, true, true, true, true, true, true][i]?.getD false
def roots11 (i x : Nat) : Bool := ([[true, false, false, true, false, false, false, false], [false, true, false, true, false, false, false, false], [false, false, true, true, false, false, false, false], [true, false, false, false, true, false, false, false], [false, true, false, false, true, false, false, false], [false, false, true, false, true, false, false, false], [false, false, false, true, true, false, false, false], [true, true, false, false, false, true, false, false], [true, false, true, false, false, false, true, false], [false, true, true, false, false, false, false, true]][i]?.getD [])[x]?.getD false
theorem price_11 : PriceClaim 8 5 lines11 cut11 120 120 480 720 := by
  exact certifyPrice 8 5 lines11 cut11 120 120 480 720 rfl rfl rfl rfl rfl
theorem list_11 : TableClaim 8 5 lines11 cut11 10 roots11 := by
  exact certifyTable 8 5 lines11 cut11 10 roots11 rfl rfl
theorem class_11 : First 8 5 lines11 (roots11 0) ∧ Proper 8 (roots11 0) cut11 ∧ Interaction 8 5 lines11 cut11 ∧ ¬First 8 5 lines11 cut11 := by
  exact earlier list_11 rfl
def word11_0 (i : Nat) : Nat := [2, 3, 5, 0, 1, 4][i]?.getD 0
def clock11_0 (i : Nat) : Nat := [3, 4, 0, 1, 5, 2][i]?.getD 0
def late11_0 (i : Nat) : Bool := [true, false, false, true, false][i]?.getD false
def failed11_0 (i : Nat) : Bool := [true, false, false, true, false, false, false, false][i]?.getD false
theorem path_11_0 : CaseClaim 8 5 lines11 cut11 word11_0 clock11_0 late11_0 failed11_0 false true true := by
  exact certifyCase 8 5 lines11 cut11 word11_0 clock11_0 late11_0 failed11_0 false true true rfl rfl rfl rfl rfl rfl
