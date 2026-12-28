import EditPrice
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore Overcount EditPrice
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

def membersOK (m : Nat) (s : Mark) (x : Nat) (b : Bool) :=
  !b || (lower x m && s x)

theorem valid (n m : Nat) (d : Menu) (s : Mark) (x : Nat) (b : Bool)
    (group : core n m d s=true) (member : membersOK m s x b=true) :
    ValidEdit n m d s x b := by
  refine ⟨core_ok group,?_⟩
  intro e;change b=true at e;subst b
  have a : (lower x m && s x)=true := member
  obtain ⟨l,y⟩ := (Bool.and_eq_true _ _).mp a
  exact ⟨show x<m from of_decide_eq_true l,y⟩

def PriceReceipt (n m : Nat) (d : Menu) (s : Mark) (x : Nat) (b : Bool) (q low : Nat) :=
  Tally m (Payment n m d s x b)=q ∧ Weight m (Base s x b)=low ∧
  0<low ∧ low≤q ∧ (q=low ↔ NoExtra n m d s x b)

theorem totals {n m d s x b} (ok : ValidEdit n m d s x b) (q low : Nat)
    (yes : Cost n m d s x b=q) (floor : Weight m (Base s x b)=low) :
    PriceReceipt n m d s x b q low := by
  subst q;subst low
  exact ⟨EditPrice.price_law _ _ _ _ _ _,rfl,
    Nat.mul_pos (OmissionClock.positive_law _ _ _) (OmissionClock.positive_law _ _ _),
    EditPrice.floor_law _ _ _ _ _ _ ok,neighbors_law _ _ _ _ _ _ ok⟩

def clocks (m : Nat) (w r : View) :=
  allTests m (fun j => lower (r j) m && (sameN (w (r j)) j && sameN (r (w j)) j))
def RecordEdit (n m : Nat) (d : Menu) (s : Mark) (x : Nat) (b : Bool) (w r : View)
    (u : Mark) (old changed : Bool) :=
  Order (m+1) r ∧ (∀j,j<m+1 → w (r j)=j ∧ r (w j)=j) ∧
  EqualOn m u (Opposite (Early r)) ∧
  (Full n m d u ↔ old=true) ∧
  (Flips n m d s x b u=true ↔ old≠changed) ∧
  ((if b then Shortened n m d s x u else Omitted n m d s u) ↔ changed=true)

theorem verdict {n m d s x b} (validEdit : ValidEdit n m d s x b)
    (w r : View) (u : Mark) (old changed : Bool)
    (clock : clocks (m+1) w r=true)
    (marks : allTests m (fun j => u j == Opposite (Early r) j)=true)
    (orig : (!EditPrice.Miss n m d u)=old)
    (now : Flips n m d s x b u=xor old changed) :
    RecordEdit n m d s x b w r u old changed := by
  have inv : ∀j,j<m+1 → r j<m+1 ∧ w (r j)=j ∧ r (w j)=j := by
    intro j l
    have z := (allTests_iff _ _).mp clock _ l
    simp only [Bool.and_eq_true,sameN,lower] at z
    exact ⟨of_decide_eq_true z.1,of_decide_eq_true z.2.1,of_decide_eq_true z.2.2⟩
  have status : Full n m d u ↔ old=true := by
    refine Iff.trans (full_law _ _ _ _) ?_
    change (¬Meets n m d u) ↔ old=true
    rw [← orig,← (show EditPrice.Miss n m d u=true ↔ Meets n m d u from miss_law _ _ _ _)]
    cases EditPrice.Miss n m d u <;> decide
  have changeBit : Flips n m d s x b u=true ↔ old≠changed := by
    rw [now];cases old <;> cases changed <;> decide
  refine ⟨⟨fun j l => (inv _ l).1,?_⟩,fun j l => (inv _ l).2,
    fun j l => eq_of_beq ((allTests_iff _ _).mp marks j l),status,changeBit,?_⟩
  · intro i j hi hj e
    exact Eq.trans (inv _ hi).2.1.symm ((congrArg w e).trans (inv _ hj).2.1)
  · obtain ⟨weak,strong⟩ := turn_law n m d s x u
    cases b with
    | false =>
      have q : Flips n m d s x false u=true ↔ ¬Full n m d u ∧ Omitted n m d s u :=
        drop_law n m d s u validEdit.1
      change Omitted n m d s u ↔ changed=true
      change Full n m d u → Omitted n m d s u at weak
      have transition := changeBit.symm.trans q
      clear changeBit q
      grind
    | true =>
      have q : Flips n m d s x true u=true ↔ Full n m d u ∧ ¬Shortened n m d s x u :=
        trim_law _ _ _ _ _ _
      change Shortened n m d s x u ↔ changed=true
      change Shortened n m d s x u → Full n m d u at strong
      have transition := changeBit.symm.trans q
      clear changeBit q
      grind

theorem least {n m d s x b} (_ok : ValidEdit n m d s x b) (u : Mark)
    (marks : allTests m (fun j => u j == Base s x b j)=true) :
    EqualOn m u (Base s x b) :=
  fun j l => eq_of_beq ((allTests_iff _ _).mp marks j l)

theorem neighbor {n m d s x b} (_ok : ValidEdit n m d s x b) (j : Nat)
    (p : lower j m=true) (a : Base s x b j=false)
    (v : Flips n m d s x b (Enlarge (Base s x b) j)=true) :
    j<m ∧ Base s x b j=false ∧ Flips n m d s x b (Enlarge (Base s x b) j)=true :=
  ⟨of_decide_eq_true p,a,v⟩

theorem isolated {n m d s x b q low} (p : PriceReceipt n m d s x b q low) (e : q=low) :
    NoExtra n m d s x b := p.2.2.2.2.mp e

def raw0 (i x : Nat) : Bool := ([[true, true, false, false, true], [false, false, true, true, false], [false, true, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
def rule0 (i : Nat) : Bool := [false, false, true, false, true][i]?.getD false
theorem rule_0 : ValidEdit 4 5 raw0 rule0 0 false := by
  exact valid 4 5 raw0 rule0 0 false rfl rfl
theorem price_0 : PriceReceipt 4 5 raw0 rule0 0 false 60 12 := by
  exact totals rule_0 60 12 rfl rfl
theorem edge_0 : 0 < 5 ∧ (Base rule0 0 false) 0=false ∧ Flips 4 5 raw0 rule0 0 false (Enlarge (Base rule0 0 false) 0)=true := by
  exact neighbor rule_0 0 rfl rfl rfl
def word0_0 (i : Nat) : Nat := [1, 2, 4, 0, 3, 5][i]?.getD 0
def clock0_0 (i : Nat) : Nat := [3, 0, 1, 4, 2, 5][i]?.getD 0
def late0_0 (i : Nat) : Bool := [false, false, true, false, true][i]?.getD false
theorem path_0_0 : RecordEdit 4 5 raw0 rule0 0 false word0_0 clock0_0 late0_0 false true := by
  exact verdict rule_0 word0_0 clock0_0 late0_0 false true rfl rfl rfl rfl
def word0_1 (i : Nat) : Nat := [2, 4, 0, 1, 3, 5][i]?.getD 0
def clock0_1 (i : Nat) : Nat := [2, 3, 0, 4, 1, 5][i]?.getD 0
def late0_1 (i : Nat) : Bool := [true, false, true, false, true][i]?.getD false
theorem path_0_1 : RecordEdit 4 5 raw0 rule0 0 false word0_1 clock0_1 late0_1 false true := by
  exact verdict rule_0 word0_1 clock0_1 late0_1 false true rfl rfl rfl rfl
def word0_2 (i : Nat) : Nat := [4, 0, 1, 2, 3, 5][i]?.getD 0
def clock0_2 (i : Nat) : Nat := [1, 2, 3, 4, 0, 5][i]?.getD 0
def late0_2 (i : Nat) : Bool := [true, true, true, false, true][i]?.getD false
theorem path_0_2 : RecordEdit 4 5 raw0 rule0 0 false word0_2 clock0_2 late0_2 false true := by
  exact verdict rule_0 word0_2 clock0_2 late0_2 false true rfl rfl rfl rfl
theorem base_0 : EqualOn 5 late0_0 (Base rule0 0 false) := by
  exact least rule_0 late0_0 rfl
