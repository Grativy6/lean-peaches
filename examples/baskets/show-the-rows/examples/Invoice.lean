import MatchRows
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore Overcount EditPrice BatchChange MatchRows
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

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

private theorem any_ok (n : Nat) (p : Mark) :
    anyIndex n p=true ↔ ∃j,j<n ∧ p j=true := by
  induction n with
  | zero => simp [anyIndex]
  | succ n ih =>
    rw [anyIndex,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,h,on⟩|on)
      · exact ⟨j,by omega,on⟩
      · exact ⟨n,by omega,on⟩
    · rintro ⟨j,h,on⟩
      by_cases e : j=n
      · subst j;exact Or.inr on
      · exact Or.inl ⟨j,by omega,on⟩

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

def irreducible (k m : Nat) (d : Menu) :=
  pairs k AllOn (fun i j => !FitsInside m (d i) (d j))

theorem frame (k m : Nat) (d : Menu) (s : shape k m d AllOn=true)
    (a : irreducible k m d=true) : FullBatch k m d := by
  refine ⟨?_,shape_ok s⟩
  intro i j l g sub
  by_cases e : i=j
  · exact e
  · have b := pairs_ok (k:=k) (s:=AllOn) (p:=fun i j => !FitsInside m (d i) (d j)) a
      (i:=i) (j:=j) ⟨l,g,e,rfl,rfl⟩
    have y : FitsInside m (d i) (d j)=true := (inside_law _ _ _).mpr sub
    simp [y] at b

def gap (k : Nat) (d : Menu) (i x : Nat) := Venue k d x && !(d i x)
def needed (k : Nat) (d : Menu) (x y : Nat) :=
  (sameN x y && allTests k (fun i => d i x)) ||
  anyIndex k (fun i => gap k d i x &&
    anyIndex k (fun j => !sameN i j && gap k d j y))

private theorem check_gap {k d i x} (l : i<k) :
    gap k d i x=true ↔ Hole k d i x := by
  simp [gap,Hole,ltN,both,eqB,off,lit,l]

private theorem needed_iff {m k d x y} (l : x<m) (g : y<m) :
    needed k d x y=true ↔ RowToken k m d x y := by
  unfold needed
  rw [Bool.or_eq_true,Bool.and_eq_true,allTests_iff,any_ok]
  constructor
  · rintro (⟨e,a⟩|⟨i,p,h⟩)
    · exact ⟨l,g,Or.inl ⟨show x=y from of_decide_eq_true e,a⟩⟩
    · obtain ⟨z,r⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨j,q,t⟩ := (any_ok k _).mp r
      obtain ⟨ne,v⟩ := (Bool.and_eq_true _ _).mp t
      exact ⟨l,g,Or.inr ⟨i,j,fun e => by change i=j at e;simp [sameN,e] at ne,
        (check_gap p).mp z,(check_gap q).mp v⟩⟩
  · rintro ⟨_,_,⟨e,a⟩|⟨i,j,ne,z,r⟩⟩
    · change x=y at e;exact Or.inl ⟨decide_eq_true e,a⟩
    · refine Or.inr ⟨i,z.1,(Bool.and_eq_true _ _).mpr ⟨(check_gap z.1).mpr z,?_⟩⟩
      change i≠j at ne
      exact (any_ok _ _).mpr ⟨j,r.1,(Bool.and_eq_true _ _).mpr
        ⟨by simp [sameN,ne],(check_gap r.1).mpr r⟩⟩

def exactBit (k m : Nat) (d : Menu) (s : Mark) (x y : Nat) :=
  allTests m (fun z => Slice k d s z == PairMask x y z)

private theorem exact_iff {k m d s x y} : exactBit k m d s x y=true ↔ ExactRow k m d s x y := by
  unfold exactBit
  rw [allTests_iff]
  exact ⟨fun h z l => eq_of_beq (h z l),fun h z l => beq_iff_eq.mpr (h z l)⟩

def clean (k m : Nat) (d : Menu) (s : Mark) :=
  allTests k (fun i => anyIndex m (fun x => d i x && s x))

private theorem clean_iff {k m d s} (p : FullBatch k m d) :
    clean k m d s=true ↔ MatchRows.Contains k m d s := by
  unfold clean
  rw [allTests_iff]
  apply Iff.trans _ (token_law _ _ _ _ p).symm
  constructor
  · intro h i l
    obtain ⟨x,g,z⟩ := (any_ok _ _).mp (h i l)
    exact ⟨x,g,(Bool.and_eq_true _ _).mp z⟩
  · intro h i l
    obtain ⟨x,g,z⟩ := h i l
    exact (any_ok _ _).mpr ⟨x,g,(Bool.and_eq_true _ _).mpr z⟩

def placeOK (k m : Nat) (d : Menu) (n : Nat) (h : Menu) (x y : Nat) : Nat → Bool
  | 0 => !anyIndex n (fun z => exactBit k m d (h z) x y)
  | z+1 => lower z n && exactBit k m d (h z) x y

def Place (k m : Nat) (d : Menu) (n : Nat) (h : Menu) (x y : Nat) : Nat → Prop
  | 0 => ¬∃z,z<n ∧ ExactRow k m d (h z) x y
  | z+1 => z<n ∧ ExactRow k m d (h z) x y

private theorem place_sound {k m d n h x y r} (p : placeOK k m d n h x y r=true) :
    Place k m d n h x y r := by
  cases r with
  | zero =>
    rintro ⟨z,l,e⟩
    have t : anyIndex n (fun i => exactBit k m d (h i) x y)=true :=
      (any_ok n _).mpr ⟨z,l,exact_iff.mpr e⟩
    simp [placeOK,t] at p
  | succ z =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp p
    exact ⟨of_decide_eq_true a,exact_iff.mp b⟩

private theorem place_positive {k m d n h x y r} (p : Place k m d n h x y r) :
    0<r ↔ ∃z,z<n ∧ ExactRow k m d (h z) x y := by
  cases r with
  | zero => exact ⟨fun e => False.elim (Nat.lt_irrefl _ e),fun v => False.elim (p v)⟩
  | succ z => exact ⟨fun _ => ⟨z,p⟩,fun _ => Nat.zero_lt_succ _⟩

def certCells (k m : Nat) (d : Menu) (n : Nat) (h ref : Menu) (atRow : Nat → View) :=
  allTests m (fun x => allTests m (fun y => (ref x y == needed k d x y) &&
    (!ref x y || placeOK k m d n h x y (atRow x y))))
def complete (m : Nat) (ref : Menu) (atRow : Nat → View) :=
  allTests m (fun x => allTests m (fun y => !ref x y || lower 0 (atRow x y)))
def Cells (k m : Nat) (d : Menu) (n : Nat) (h ref : Menu) (atRow : Nat → View) :=
  ∀x,x<m → ∀y,y<m → (ref x y=true ↔ RowToken k m d x y) ∧
    (ref x y=true → Place k m d n h x y (atRow x y))

theorem cells (k m : Nat) (d : Menu) (n : Nat) (h ref : Menu) (atRow : Nat → View)
    (cert : certCells k m d n h ref atRow=true) : Cells k m d n h ref atRow := by
  intro x l y g
  have a := (allTests_iff _ _).mp ((allTests_iff _ _).mp cert x l) y g
  obtain ⟨bits,witness⟩ := (Bool.and_eq_true _ _).mp a
  have same : ref x y=needed k d x y := eq_of_beq bits
  refine ⟨by rw [same];exact needed_iff l g,?_⟩
  intro yes
  apply place_sound
  rw [yes] at witness;exact witness

theorem covered {k m d n h ref atRow} (a : Cells k m d n h ref atRow) :
    CoversAll n m h k d ↔ complete m ref atRow=true := by
  constructor
  · intro cover
    apply (allTests_iff _ _).mpr
    intro x l
    apply (allTests_iff _ _).mpr
    intro y g
    cases yes : ref x y with
    | false => rfl
    | true =>
      have r := a x l y g
      have p := (place_positive (r.2 yes)).mpr (cover x y (r.1.mp yes))
      exact decide_eq_true p
  · intro enough x y token
    obtain ⟨need,whereAt⟩ := a x token.1 y token.2.1
    have yes := need.mpr token
    have w := (allTests_iff _ _).mp ((allTests_iff _ _).mp enough x token.1) y token.2.1
    rw [yes] at w
    apply (place_positive (whereAt yes)).mp
    exact of_decide_eq_true w

def Report (k m : Nat) (d : Menu) (n : Nat) (h : Menu) (bad : Mark)
    (floor : Nat) (supplied clear ok : Bool) :=
  PairCount k=floor ∧
  (∀z,z<n → (bad z=false ↔ MatchRows.Contains k m d (h z))) ∧
  (CoversAll n m h k d ↔ supplied=true) ∧ (NoStrays n m h k d ↔ clear=true) ∧
  (Narrowed n m h k d ↔ ok=true) ∧ (supplied=true → floor≤n)

theorem report {k m d n h ref atRow} (p : FullBatch k m d) (a : Cells k m d n h ref atRow)
    (bad : Mark) (floor : Nat) (supplied clear ok : Bool)
    (cost : PairCount k=floor)
    (defects : allTests n (fun z => bad z == !clean k m d (h z))=true)
    (s : complete m ref atRow=supplied) (c : allTests n (fun z => !bad z)=clear)
    (v : (supplied && clear)=ok) :
    Report k m d n h bad floor supplied clear ok := by
  have each : ∀z,z<n → (bad z=false ↔ MatchRows.Contains k m d (h z)) := by
    intro z l
    have e : bad z=(!clean k m d (h z)) := eq_of_beq ((allTests_iff _ _).mp defects z l)
    rw [e,← clean_iff p]
    cases clean k m d (h z) <;> decide
  have supply : CoversAll n m h k d ↔ supplied=true := by rw [← s];exact covered a
  have good : NoStrays n m h k d ↔ clear=true := by
    rw [← c,allTests_iff]
    constructor
    · intro all z l
      simp [(each z l).mpr (all z l)]
    · intro all z l
      exact (each z l).mp (by simpa using all z l)
  refine ⟨cost,each,supply,good,?_,fun y => cost ▸ lower_law _ _ _ _ _ p (supply.mpr y)⟩
  have f : Narrowed n m h k d ↔ CoversAll n m h k d ∧ NoStrays n m h k d := rows_law _ _ _ _ _ p
  rw [f,← v,Bool.and_eq_true,supply,good]

def lines0 (i x : Nat) : Bool := ([[true, true, true, true, false, false], [true, true, true, false, true, false], [true, false, false, true, true, false]][i]?.getD [])[x]?.getD false
def rows0 (i x : Nat) : Bool := ([[true, false, false, false, false, true], [false, true, false, true, false, false], [false, false, true, true, false, true], [false, true, false, false, true, false], [false, false, true, false, true, true], [false, false, false, true, true, false], [false, true, false, true, false, true], [true, true, true, true, true, true]][i]?.getD [])[x]?.getD false
def required0 (i x : Nat) : Bool := ([[true, false, false, false, false, false], [false, false, false, true, true, false], [false, false, false, true, true, false], [false, true, true, false, true, false], [false, true, true, true, false, false], [false, false, false, false, false, false]][i]?.getD [])[x]?.getD false
def found0 (i x : Nat) : Nat := ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 2, 4, 0], [0, 0, 0, 3, 5, 0], [0, 2, 3, 0, 6, 0], [0, 4, 5, 6, 0, 0], [0, 0, 0, 0, 0, 0]][i]?.getD [])[x]?.getD 0
def conflicts0 (i : Nat) : Bool := [false, false, false, false, false, false, false, false][i]?.getD false
theorem frame_0 : FullBatch 3 6 lines0 := by
  exact frame 3 6 lines0 rfl rfl
theorem cells_0 : Cells 3 6 lines0 8 rows0 required0 found0 := by
  exact cells 3 6 lines0 8 rows0 required0 found0 rfl
theorem report_0 : Report 3 6 lines0 8 rows0 conflicts0 3 true true true := by
  exact report frame_0 cells_0 conflicts0 3 true true true rfl rfl rfl rfl rfl

def lines1 (i x : Nat) : Bool := ([[true, true, true, true, false, false], [true, true, true, false, true, false], [true, false, false, true, true, false]][i]?.getD [])[x]?.getD false
def rows1 (i x : Nat) : Bool := ([[true, false, false, false, false, true], [false, true, false, true, false, false], [false, false, true, true, false, true], [false, true, false, false, true, false], [false, true, false, false, true, false], [false, false, false, true, true, false], [false, true, false, true, false, true], [true, true, true, true, true, true]][i]?.getD [])[x]?.getD false
def required1 (i x : Nat) : Bool := ([[true, false, false, false, false, false], [false, false, false, true, true, false], [false, false, false, true, true, false], [false, true, true, false, true, false], [false, true, true, true, false, false], [false, false, false, false, false, false]][i]?.getD [])[x]?.getD false
def found1 (i x : Nat) : Nat := ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 2, 4, 0], [0, 0, 0, 3, 0, 0], [0, 2, 3, 0, 6, 0], [0, 4, 0, 6, 0, 0], [0, 0, 0, 0, 0, 0]][i]?.getD [])[x]?.getD 0
def conflicts1 (i : Nat) : Bool := [false, false, false, false, false, false, false, false][i]?.getD false
theorem frame_1 : FullBatch 3 6 lines1 := by
  exact frame 3 6 lines1 rfl rfl
theorem cells_1 : Cells 3 6 lines1 8 rows1 required1 found1 := by
  exact cells 3 6 lines1 8 rows1 required1 found1 rfl
theorem report_1 : Report 3 6 lines1 8 rows1 conflicts1 3 false true false := by
  exact report frame_1 cells_1 conflicts1 3 false true false rfl rfl rfl rfl rfl

def lines2 (i x : Nat) : Bool := ([[true, true, true, true, false, false], [true, true, true, false, true, false], [true, false, false, true, true, false]][i]?.getD [])[x]?.getD false
def rows2 (i x : Nat) : Bool := ([[true, false, false, false, false, true], [false, true, false, true, false, false], [false, false, true, true, false, true], [false, true, false, false, true, false], [false, false, true, false, true, true], [false, false, false, true, true, false], [false, true, false, true, false, true], [true, true, true, true, true, true], [false, true, false, false, false, false]][i]?.getD [])[x]?.getD false
def required2 (i x : Nat) : Bool := ([[true, false, false, false, false, false], [false, false, false, true, true, false], [false, false, false, true, true, false], [false, true, true, false, true, false], [false, true, true, true, false, false], [false, false, false, false, false, false]][i]?.getD [])[x]?.getD false
def found2 (i x : Nat) : Nat := ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 2, 4, 0], [0, 0, 0, 3, 5, 0], [0, 2, 3, 0, 6, 0], [0, 4, 5, 6, 0, 0], [0, 0, 0, 0, 0, 0]][i]?.getD [])[x]?.getD 0
def conflicts2 (i : Nat) : Bool := [false, false, false, false, false, false, false, false, true][i]?.getD false
theorem frame_2 : FullBatch 3 6 lines2 := by
  exact frame 3 6 lines2 rfl rfl
theorem cells_2 : Cells 3 6 lines2 9 rows2 required2 found2 := by
  exact cells 3 6 lines2 9 rows2 required2 found2 rfl
theorem report_2 : Report 3 6 lines2 9 rows2 conflicts2 3 true false false := by
  exact report frame_2 cells_2 conflicts2 3 true false false rfl rfl rfl rfl rfl

def lines3 (i x : Nat) : Bool := ([[true, true, true, true, false, false], [true, true, true, false, true, false], [true, false, false, true, true, false]][i]?.getD [])[x]?.getD false
def rows3 (i x : Nat) : Bool := ([[true, false, false, false, false, true], [false, true, false, true, false, false], [false, false, true, true, false, true], [false, true, false, false, true, false], [false, true, false, false, false, false], [false, false, false, true, true, false], [false, true, false, true, false, true], [true, true, true, true, true, true]][i]?.getD [])[x]?.getD false
def required3 (i x : Nat) : Bool := ([[true, false, false, false, false, false], [false, false, false, true, true, false], [false, false, false, true, true, false], [false, true, true, false, true, false], [false, true, true, true, false, false], [false, false, false, false, false, false]][i]?.getD [])[x]?.getD false
def found3 (i x : Nat) : Nat := ([[1, 0, 0, 0, 0, 0], [0, 0, 0, 2, 4, 0], [0, 0, 0, 3, 0, 0], [0, 2, 3, 0, 6, 0], [0, 4, 0, 6, 0, 0], [0, 0, 0, 0, 0, 0]][i]?.getD [])[x]?.getD 0
def conflicts3 (i : Nat) : Bool := [false, false, false, false, true, false, false, false][i]?.getD false
theorem frame_3 : FullBatch 3 6 lines3 := by
  exact frame 3 6 lines3 rfl rfl
theorem cells_3 : Cells 3 6 lines3 8 rows3 required3 found3 := by
  exact cells 3 6 lines3 8 rows3 required3 found3 rfl
theorem report_3 : Report 3 6 lines3 8 rows3 conflicts3 3 false false false := by
  exact report frame_3 cells_3 conflicts3 3 false false false rfl rfl rfl rfl rfl

def lines4 (i x : Nat) : Bool := ([[true, false], [false, true]][i]?.getD [])[x]?.getD false
def rows4 (i x : Nat) : Bool := ([[true, true]][i]?.getD [])[x]?.getD false
def required4 (i x : Nat) : Bool := ([[false, true], [true, false]][i]?.getD [])[x]?.getD false
def found4 (i x : Nat) : Nat := ([[0, 1], [1, 0]][i]?.getD [])[x]?.getD 0
def conflicts4 (i : Nat) : Bool := [false][i]?.getD false
theorem frame_4 : FullBatch 2 2 lines4 := by
  exact frame 2 2 lines4 rfl rfl
theorem cells_4 : Cells 2 2 lines4 1 rows4 required4 found4 := by
  exact cells 2 2 lines4 1 rows4 required4 found4 rfl
theorem report_4 : Report 2 2 lines4 1 rows4 conflicts4 1 true true true := by
  exact report frame_4 cells_4 conflicts4 1 true true true rfl rfl rfl rfl rfl

def lines5 (i x : Nat) : Bool := ([[true, false], [false, true]][i]?.getD [])[x]?.getD false
def rows5 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
def required5 (i x : Nat) : Bool := ([[false, true], [true, false]][i]?.getD [])[x]?.getD false
def found5 (i x : Nat) : Nat := ([[0, 0], [0, 0]][i]?.getD [])[x]?.getD 0
def conflicts5 (i : Nat) : Bool := [][i]?.getD false
theorem frame_5 : FullBatch 2 2 lines5 := by
  exact frame 2 2 lines5 rfl rfl
theorem cells_5 : Cells 2 2 lines5 0 rows5 required5 found5 := by
  exact cells 2 2 lines5 0 rows5 required5 found5 rfl
theorem report_5 : Report 2 2 lines5 0 rows5 conflicts5 1 false true false := by
  exact report frame_5 cells_5 conflicts5 1 false true false rfl rfl rfl rfl rfl

def lines6 (i x : Nat) : Bool := ([[false, true], [true, false]][i]?.getD [])[x]?.getD false
def rows6 (i x : Nat) : Bool := ([[false, false]][i]?.getD [])[x]?.getD false
def required6 (i x : Nat) : Bool := ([[false, true], [true, false]][i]?.getD [])[x]?.getD false
def found6 (i x : Nat) : Nat := ([[0, 0], [0, 0]][i]?.getD [])[x]?.getD 0
def conflicts6 (i : Nat) : Bool := [true][i]?.getD false
theorem frame_6 : FullBatch 2 2 lines6 := by
  exact frame 2 2 lines6 rfl rfl
theorem cells_6 : Cells 2 2 lines6 1 rows6 required6 found6 := by
  exact cells 2 2 lines6 1 rows6 required6 found6 rfl
theorem report_6 : Report 2 2 lines6 1 rows6 conflicts6 1 false false false := by
  exact report frame_6 cells_6 conflicts6 1 false false false rfl rfl rfl rfl rfl

def lines7 (i x : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true]][i]?.getD [])[x]?.getD false
def rows7 (i x : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true], [true, true, true]][i]?.getD [])[x]?.getD false
def required7 (i x : Nat) : Bool := ([[false, true, true], [true, false, true], [true, true, false]][i]?.getD [])[x]?.getD false
def found7 (i x : Nat) : Nat := ([[0, 1, 2], [1, 0, 3], [2, 3, 0]][i]?.getD [])[x]?.getD 0
def conflicts7 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
theorem frame_7 : FullBatch 3 3 lines7 := by
  exact frame 3 3 lines7 rfl rfl
theorem cells_7 : Cells 3 3 lines7 4 rows7 required7 found7 := by
  exact cells 3 3 lines7 4 rows7 required7 found7 rfl
theorem report_7 : Report 3 3 lines7 4 rows7 conflicts7 3 true true true := by
  exact report frame_7 cells_7 conflicts7 3 true true true rfl rfl rfl rfl rfl

def lines8 (i x : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true]][i]?.getD [])[x]?.getD false
def rows8 (i x : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true], [true, false, false]][i]?.getD [])[x]?.getD false
def required8 (i x : Nat) : Bool := ([[false, true, true], [true, false, true], [true, true, false]][i]?.getD [])[x]?.getD false
def found8 (i x : Nat) : Nat := ([[0, 1, 2], [1, 0, 3], [2, 3, 0]][i]?.getD [])[x]?.getD 0
def conflicts8 (i : Nat) : Bool := [false, false, false, true][i]?.getD false
theorem frame_8 : FullBatch 3 3 lines8 := by
  exact frame 3 3 lines8 rfl rfl
theorem cells_8 : Cells 3 3 lines8 4 rows8 required8 found8 := by
  exact cells 3 3 lines8 4 rows8 required8 found8 rfl
theorem report_8 : Report 3 3 lines8 4 rows8 conflicts8 3 true false false := by
  exact report frame_8 cells_8 conflicts8 3 true false false rfl rfl rfl rfl rfl

def lines9 (i x : Nat) : Bool := ([[true, true, false, false], [true, false, true, true]][i]?.getD [])[x]?.getD false
def rows9 (i x : Nat) : Bool := ([[true, false, false, false], [false, true, true, false], [false, true, false, true]][i]?.getD [])[x]?.getD false
def required9 (i x : Nat) : Bool := ([[true, false, false, false], [false, false, true, true], [false, true, false, false], [false, true, false, false]][i]?.getD [])[x]?.getD false
def found9 (i x : Nat) : Nat := ([[1, 0, 0, 0], [0, 0, 2, 3], [0, 2, 0, 0], [0, 3, 0, 0]][i]?.getD [])[x]?.getD 0
def conflicts9 (i : Nat) : Bool := [false, false, false][i]?.getD false
theorem frame_9 : FullBatch 2 4 lines9 := by
  exact frame 2 4 lines9 rfl rfl
theorem cells_9 : Cells 2 4 lines9 3 rows9 required9 found9 := by
  exact cells 2 4 lines9 3 rows9 required9 found9 rfl
theorem report_9 : Report 2 4 lines9 3 rows9 conflicts9 1 true true true := by
  exact report frame_9 cells_9 conflicts9 1 true true true rfl rfl rfl rfl rfl

def lines10 (i x : Nat) : Bool := ([[true, true, false, false], [true, false, true, true]][i]?.getD [])[x]?.getD false
def rows10 (i x : Nat) : Bool := ([[false, true, true, false], [false, true, false, true], [true, true, true, false], [true, true, false, true]][i]?.getD [])[x]?.getD false
def required10 (i x : Nat) : Bool := ([[true, false, false, false], [false, false, true, true], [false, true, false, false], [false, true, false, false]][i]?.getD [])[x]?.getD false
def found10 (i x : Nat) : Nat := ([[0, 0, 0, 0], [0, 0, 1, 2], [0, 1, 0, 0], [0, 2, 0, 0]][i]?.getD [])[x]?.getD 0
def conflicts10 (i : Nat) : Bool := [false, false, false, false][i]?.getD false
theorem frame_10 : FullBatch 2 4 lines10 := by
  exact frame 2 4 lines10 rfl rfl
theorem cells_10 : Cells 2 4 lines10 4 rows10 required10 found10 := by
  exact cells 2 4 lines10 4 rows10 required10 found10 rfl
theorem report_10 : Report 2 4 lines10 4 rows10 conflicts10 1 false true false := by
  exact report frame_10 cells_10 conflicts10 1 false true false rfl rfl rfl rfl rfl

def lines11 (i x : Nat) : Bool := ([[true, true, true, false], [true, true, false, true], [true, false, true, true], [false, true, true, true]][i]?.getD [])[x]?.getD false
def rows11 (i x : Nat) : Bool := ([[true, true, false, false], [true, false, true, false], [false, true, true, false], [true, false, false, true], [false, true, false, true], [false, false, true, true]][i]?.getD [])[x]?.getD false
def required11 (i x : Nat) : Bool := ([[false, true, true, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]][i]?.getD [])[x]?.getD false
def found11 (i x : Nat) : Nat := ([[0, 1, 2, 4], [1, 0, 3, 5], [2, 3, 0, 6], [4, 5, 6, 0]][i]?.getD [])[x]?.getD 0
def conflicts11 (i : Nat) : Bool := [false, false, false, false, false, false][i]?.getD false
theorem frame_11 : FullBatch 4 4 lines11 := by
  exact frame 4 4 lines11 rfl rfl
theorem cells_11 : Cells 4 4 lines11 6 rows11 required11 found11 := by
  exact cells 4 4 lines11 6 rows11 required11 found11 rfl
theorem report_11 : Report 4 4 lines11 6 rows11 conflicts11 6 true true true := by
  exact report frame_11 cells_11 conflicts11 6 true true true rfl rfl rfl rfl rfl
