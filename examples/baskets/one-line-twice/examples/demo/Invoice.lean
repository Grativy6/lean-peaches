import Overcount
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore Overcount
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


def hit (n m : Nat) (d : Menu) (s : Mark) :=
  allTests n (fun i => oneTest m (fun j => d i j && s j))
def core (n m : Nat) (d : Menu) (s : Mark) :=
  hit n m d s && allTests m (fun j => !s j || !hit n m d (Erase s j))

private theorem any_hit (m : Nat) (p : Mark) (i : Nat) (l : i<m) (h : p i=true) :
    oneTest m p=true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [oneTest,Bool.or_eq_true]
    by_cases e : i=m
    · subst i;exact Or.inr h
    · exact Or.inl (ih (by omega))

private theorem hit_iff (n m : Nat) (d : Menu) (s : Mark) :
    hit n m d s=true ↔ Meets n m d s := by
  rw [hit,allTests_iff]
  constructor
  · intro x i l
    obtain ⟨j,h,v⟩ := oneTest_sound _ _ (x i l)
    exact ⟨j,h,(Bool.and_eq_true _ _).mp v⟩
  · intro x i l
    obtain ⟨j,h,v⟩ := x i l
    exact any_hit _ _ j h ((Bool.and_eq_true _ _).mpr v)

private theorem core_ok {n m : Nat} {d : Menu} {s : Mark} (v : core n m d s=true) :
    Minimal n m d s := by
  obtain ⟨yes,all⟩ := (Bool.and_eq_true _ _).mp v
  apply (Overcount.delete_law _ _ _ _).mpr
  refine ⟨(hit_iff _ _ _ _).mp yes,?_⟩
  intro j l on small
  change s j=true at on
  have h := (allTests_iff _ _).mp all _ l
  simp [on,(hit_iff _ _ _ _).mpr small] at h

def exactMark (m : Nat) (s u : Mark) := allTests m (fun i => s i == u i)

private theorem exact_mark (m : Nat) (s u : Mark) : exactMark m s u=true ↔ EqualOn m s u := by
  rw [exactMark,allTests_iff]
  exact ⟨fun e j l => eq_of_beq (e _ l),fun e j l => by rw [show s j=u j from e _ l];simp⟩

def okRows (n m : Nat) (d : Menu) (k : Nat) (b : Menu) (c : View) :=
  allTests k (fun i => core n m d (b i) &&
   (sameN (Volume n m (Narrow d (b i))) (c i) &&
    allTests k (fun l => sameN i l || !exactMark m (b i) (b l)))) &&
  cube m (fun s => !core n m d s || oneTest k (fun i => exactMark m (b i) s))

def catalog (k m : Nat) (b : Menu) (i : Nat) (s : Mark) := i<k ∧ EqualOn m (b i) s

def ReceiptRows (n m : Nat) (d : Menu) (k : Nat) (b : Menu) (c : View) :=
  (∀i,i<k → Minimal n m d (b i) ∧ Replica n m d (b i) (c i)) ∧
   Indexed m k (Minimal n m d) (catalog k m b)

private theorem core_true {n m : Nat} {d : Menu} {s : Mark} (v : Minimal n m d s) :
    core n m d s=true := by
  obtain ⟨a,h⟩ := (Overcount.delete_law _ _ _ _).mp v
  refine (Bool.and_eq_true _ _).mpr ⟨(hit_iff _ _ _ _).mpr a,(allTests_iff _ _).mpr ?_⟩
  intro j l
  cases e : s j with
  | false => rfl
  | true =>
    have p := h j l e
    cases z : hit n m d (Erase s j) with
    | true => exact False.elim (p ((hit_iff _ _ _ _).mp z))
    | false => rfl

private theorem transport {n m : Nat} {d : Menu} {s u : Mark} (a : Minimal n m d s)
    (eq : EqualOn m s u) : Minimal n m d u := by
  constructor
  · intro i l
    obtain ⟨j,h,y,on⟩ := a.1 i l
    exact ⟨j,h,y,Eq.trans (Eq.symm (eq _ h)) on⟩
  · intro v h inc
    have sub : EveryQuote.Sub m v s := fun j l on => Eq.trans (eq j l) (inc j l on)
    exact fun j l => Eq.trans (a.2 _ h sub j l) (eq j l)

theorem checkRows (n m : Nat) (d : Menu) (k : Nat) (b : Menu) (c : View)
    (ok : okRows n m d k b c=true) : ReceiptRows n m d k b c := by
  obtain ⟨every,all⟩ := (Bool.and_eq_true _ _).mp ok
  have good := fun i li => (Bool.and_eq_true _ _).mp ((allTests_iff _ _).mp every i li)
  have rule := fun i li => core_ok (good i li).1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i l
    have e : Volume n m (Narrow d (b i))=c i := of_decide_eq_true ((Bool.and_eq_true _ _).mp (good i l).2).1
    rw [← e]
    exact ⟨rule _ l,multiplicity_law _ _ _ _ (rule _ l)⟩
  · rintro i s ⟨l,e⟩
    exact ⟨l,transport (rule _ l) e⟩
  · intro i l;exact ⟨b i,l,fun _ _ => rfl⟩
  · intro s h
    obtain ⟨v,e,test⟩ := cube_ok _ _ all s
    have yes : core n m d v=true := core_true (transport h e)
    obtain ⟨i,l,z⟩ := oneTest_sound _ _ ((Bool.or_eq_true _ _).mp test |>.resolve_left
      (by simp [yes]))
    exact ⟨i,l,fun j lj => Eq.trans ((exact_mark _ _ _).mp z j lj) (e j lj).symm⟩
  · rintro x y s u ⟨l,e⟩ ⟨p,f⟩
    constructor
    · intro same;change x=y at same;subst y
      exact fun j h => Eq.trans (Eq.symm (e _ h)) (f _ h)
    · intro eq
      have test : exactMark m (b x) (b y)=true :=
        (exact_mark _ _ _).mpr (fun j hj => Eq.trans (e _ hj) (Eq.trans (eq _ hj) (Eq.symm (f _ hj))))
      have id := (allTests_iff _ _).mp ((Bool.and_eq_true _ _).mp (good x l).2).2 _ p
      exact show x=y from of_decide_eq_true ((Bool.or_eq_true _ _).mp id |>.resolve_right (by simp [test]))

def Audit (n m : Nat) (d : Menu) (k : Nat) (b : Menu) (c : View) (total again extra : Nat) :=
  Volume n m d=total ∧ ReceiptRows n m d k b c ∧
    (∀q,Lists m q (Minimal n m d) ↔ k≤q) ∧
    (ProductExact n m d ↔ total=k) ∧ sumN k c=k+again ∧ total=sumN k c+extra

theorem account {n m : Nat} {d : Menu} {k : Nat} {b : Menu} {c : View}
    (book : ReceiptRows n m d k b c) (total again extra : Nat)
    (cost : Volume n m d=total) (repeats : sumN k c=k+again) (rest : total=sumN k c+extra) :
    Audit n m d k b c total again extra := by
  have law := fun q => space_law _ _ _ _ q book.2
  refine ⟨cost,book,law,?_,repeats,rest⟩
  constructor
  · intro exactPrice
    have x : Volume n m d≤k := (exactPrice k).mp ((law _).mpr (Nat.le_refl _))
    omega
  · intro e q
    change _ ↔ Volume n m d≤q
    rw [cost,e];exact law q

def pathOK (n m : Nat) (d : Menu) (w : View) (s : Mark) :=
  allTests n (fun i => lower (w i) m && d i (w i)) && exactMark m (Names n w) s
theorem decoded (n m : Nat) (d : Menu) (w : View) (s : Mark) (z : Nat)
    (valid : pathOK n m d w s=true) (serial : Serial n m d w=z) :
    Produces n m d s w ∧ Serial n m d w=z := by
  obtain ⟨all,on⟩ := (Bool.and_eq_true _ _).mp valid
  refine ⟨⟨?_,(exact_mark _ _ _).mp on⟩,serial⟩
  intro i l
  obtain ⟨h,y⟩ := (Bool.and_eq_true _ _).mp ((allTests_iff _ _).mp all i l)
  exact ⟨show w i<m from of_decide_eq_true h,y⟩

def Overlap (n m : Nat) (d : Menu) (s u : Mark) (z y : Nat) (again : Bool) :=
  z≠y ∧ EveryQuote.Sub m u s ∧ Saves n m d ∧
   (if again then EqualOn m s u else ¬Minimal n m d s)

theorem comparePaths {n m : Nat} {d : Menu} {w v : View} {s u : Mark} {z y : Nat}
    (a : Produces n m d s w ∧ Serial n m d w=z)
    (b : Produces n m d u v ∧ Serial n m d v=y)
    (again : Bool) (diff : sameN z y=false) (inc : FitsInside m u s=true)
    (matchFlag : exactMark m s u=again) : Overlap n m d s u z y again := by
  have ne : z≠y := by simpa [sameN] using diff
  have sub := (inside_law _ _ _).mp inc
  have r : Redundant n m d w v := by
    refine ⟨a.1.1,b.1.1,?_,?_⟩
    · unfold neN;rw [a.2,b.2];exact ne
    · intro j l on
      exact Eq.trans (a.1.2 j l) (sub _ l (Eq.trans (Eq.symm (b.1.2 j l)) on))
  refine ⟨ne,sub,(save_law _ _ _).mpr ⟨_,_,r⟩,?_⟩
  cases again with
  | true => exact (exact_mark _ _ _).mp matchFlag
  | false =>
    intro small
    have hit : Meets n m d u := by
      intro i li
      obtain ⟨j,l,has,on⟩ := union_law _ _ _ _ b.1.1 i li
      exact ⟨j,l,has,Eq.trans (Eq.symm (b.1.2 _ l)) on⟩
    have eq := small.2 u hit sub
    exact Bool.noConfusion (Eq.trans (Eq.symm matchFlag) ((exact_mark _ _ _).mpr
      (fun j l => Eq.symm (eq j l))))

def SeparateLines (n m : Nat) (d : Menu) (k : Nat) (b : Menu) :=
  ∀w,Choices n m d w →
  (Minimal n m d (Names n w) ↔
    ∃ i,i<k ∧ Produces n m d (b i) w ∧ ∀j,j<k → Produces n m d (b j) w → i=j)

theorem partition {n m : Nat} {d : Menu} {k : Nat} {b : Menu} {c : View}
    (book : ReceiptRows n m d k b c) : SeparateLines n m d k b := by
  intro w choices
  obtain ⟨_,_,cover,ids⟩ := book.2
  constructor
  · intro small
    obtain ⟨i,h,eq⟩ := cover _ small
    refine ⟨i,h,⟨choices,fun j l => Eq.symm (eq j l)⟩,?_⟩
    intro j l p
    exact (ids i j _ _ ⟨h,eq⟩ ⟨l,fun z t => Eq.symm (p.2 z t)⟩).mpr (fun _ _ => rfl)
  · rintro ⟨i,h,p,_⟩
    exact transport (book.1 _ h).1 (fun j l => Eq.symm (p.2 j l))

def raw0 (i x : Nat) : Bool := ([[true, true, false, false, true], [false, false, true, true, false], [false, true, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
def lines0 (i x : Nat) : Bool := ([[false, true, false, true, false], [true, false, true, true, false], [false, false, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
def copies0 (i : Nat) : Nat := [1, 2, 2, 2][i]?.getD 0
theorem list_0 : ReceiptRows 4 5 raw0 4 lines0 copies0 := by
  exact checkRows 4 5 raw0 4 lines0 copies0 (by decide +kernel)
theorem cost_0 : Audit 4 5 raw0 4 lines0 copies0 36 3 29 := by
  exact account list_0 36 3 29 rfl rfl rfl
theorem ledger_0 : SeparateLines 4 5 raw0 4 lines0 := by
  exact partition list_0
def path0_0 (i : Nat) : Nat := [0, 2, 1, 3][i]?.getD 0
def group0_0 (i : Nat) : Bool := [true, true, true, true, false][i]?.getD false
theorem route_0_0 : Produces 4 5 raw0 group0_0 path0_0 ∧ Serial 4 5 raw0 path0_0=0 := by
  exact decoded 4 5 raw0 path0_0 group0_0 0 rfl rfl
def path0_1 (i : Nat) : Nat := [1, 2, 1, 3][i]?.getD 0
def group0_1 (i : Nat) : Bool := [false, true, true, true, false][i]?.getD false
theorem route_0_1 : Produces 4 5 raw0 group0_1 path0_1 ∧ Serial 4 5 raw0 path0_1=12 := by
  exact decoded 4 5 raw0 path0_1 group0_1 12 rfl rfl
def path0_2 (i : Nat) : Nat := [4, 2, 4, 4][i]?.getD 0
def group0_2 (i : Nat) : Bool := [false, false, true, false, true][i]?.getD false
theorem route_0_2 : Produces 4 5 raw0 group0_2 path0_2 ∧ Serial 4 5 raw0 path0_2=29 := by
  exact decoded 4 5 raw0 path0_2 group0_2 29 rfl rfl
def path0_3 (i : Nat) : Nat := [4, 2, 2, 4][i]?.getD 0
def group0_3 (i : Nat) : Bool := [false, false, true, false, true][i]?.getD false
theorem route_0_3 : Produces 4 5 raw0 group0_3 path0_3 ∧ Serial 4 5 raw0 path0_3=27 := by
  exact decoded 4 5 raw0 path0_3 group0_3 27 rfl rfl
theorem witness_0_0 : Overlap 4 5 raw0 group0_0 group0_1 0 12 false := by
  exact comparePaths route_0_0 route_0_1 false rfl rfl rfl
theorem witness_0_1 : Overlap 4 5 raw0 group0_2 group0_3 29 27 true := by
  exact comparePaths route_0_2 route_0_3 true rfl rfl rfl
