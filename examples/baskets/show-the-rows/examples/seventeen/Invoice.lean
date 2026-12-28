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

def lines0 (i x : Nat) : Bool := ([[false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true], [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true], [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true], [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true], [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true], [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true], [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true], [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true], [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true], [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true], [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true], [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true], [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false]][i]?.getD [])[x]?.getD false
def rows0 (i x : Nat) : Bool := ([[true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false], [true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false], [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false], [true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false], [true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false], [true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false], [true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false], [true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false], [true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false], [true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false], [true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false], [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false], [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true], [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true]][i]?.getD [])[x]?.getD false
def required0 (i x : Nat) : Bool := ([[false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true], [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true], [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true], [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true], [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true], [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true], [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true], [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true], [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true], [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true], [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true], [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true], [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true], [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true], [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true], [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false]][i]?.getD [])[x]?.getD false
def found0 (i x : Nat) : Nat := ([[0, 1, 2, 4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 106, 121], [1, 0, 3, 5, 8, 12, 17, 23, 30, 38, 47, 57, 68, 80, 93, 107, 122], [2, 3, 0, 6, 9, 13, 18, 24, 31, 39, 48, 58, 69, 81, 94, 108, 123], [4, 5, 6, 0, 10, 14, 19, 25, 32, 40, 49, 59, 70, 82, 95, 109, 124], [7, 8, 9, 10, 0, 15, 20, 26, 33, 41, 50, 60, 71, 83, 96, 110, 125], [11, 12, 13, 14, 15, 0, 21, 27, 34, 42, 51, 61, 72, 84, 97, 111, 126], [16, 17, 18, 19, 20, 21, 0, 28, 35, 43, 52, 62, 73, 85, 98, 112, 127], [22, 23, 24, 25, 26, 27, 28, 0, 36, 44, 53, 63, 74, 86, 99, 113, 128], [29, 30, 31, 32, 33, 34, 35, 36, 0, 45, 54, 64, 75, 87, 100, 114, 129], [37, 38, 39, 40, 41, 42, 43, 44, 45, 0, 55, 65, 76, 88, 101, 115, 130], [46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 0, 66, 77, 89, 102, 116, 131], [56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 0, 78, 90, 103, 117, 132], [67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 0, 91, 104, 118, 133], [79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 0, 105, 119, 134], [92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 0, 120, 135], [106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 0, 136], [121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 0]][i]?.getD [])[x]?.getD 0
def conflicts0 (i : Nat) : Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false][i]?.getD false
theorem frame_0 : FullBatch 17 17 lines0 := by
  exact frame 17 17 lines0 rfl rfl
theorem cells_0 : Cells 17 17 lines0 136 rows0 required0 found0 := by
  exact cells 17 17 lines0 136 rows0 required0 found0 rfl
theorem report_0 : Report 17 17 lines0 136 rows0 conflicts0 136 true true true := by
  exact report frame_0 cells_0 conflicts0 136 true true true rfl rfl rfl rfl rfl
