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

def raw1 (i x : Nat) : Bool := ([[true, true, false, false, true], [false, false, true, true, false], [false, true, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
def rule1 (i : Nat) : Bool := [false, false, true, false, true][i]?.getD false
theorem rule_1 : ValidEdit 4 5 raw1 rule1 4 true := by
  exact valid 4 5 raw1 rule1 4 true rfl rfl
theorem price_1 : PriceReceipt 4 5 raw1 rule1 4 true 72 24 := by
  exact totals rule_1 72 24 rfl rfl
theorem edge_1 : 0 < 5 ∧ (Base rule1 4 true) 0=false ∧ Flips 4 5 raw1 rule1 4 true (Enlarge (Base rule1 4 true) 0)=true := by
  exact neighbor rule_1 0 rfl rfl rfl
def word1_0 (i : Nat) : Nat := [1, 2, 4, 5, 0, 3][i]?.getD 0
def clock1_0 (i : Nat) : Nat := [4, 0, 1, 5, 2, 3][i]?.getD 0
def late1_0 (i : Nat) : Bool := [false, false, true, false, false][i]?.getD false
theorem path_1_0 : RecordEdit 4 5 raw1 rule1 4 true word1_0 clock1_0 late1_0 true false := by
  exact verdict rule_1 word1_0 clock1_0 late1_0 true false rfl rfl rfl rfl
def word1_1 (i : Nat) : Nat := [2, 4, 5, 0, 1, 3][i]?.getD 0
def clock1_1 (i : Nat) : Nat := [3, 4, 0, 5, 1, 2][i]?.getD 0
def late1_1 (i : Nat) : Bool := [true, false, true, false, false][i]?.getD false
theorem path_1_1 : RecordEdit 4 5 raw1 rule1 4 true word1_1 clock1_1 late1_1 true false := by
  exact verdict rule_1 word1_1 clock1_1 late1_1 true false rfl rfl rfl rfl
def word1_2 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5][i]?.getD 0
def clock1_2 (i : Nat) : Nat := [0, 1, 2, 3, 4, 5][i]?.getD 0
def late1_2 (i : Nat) : Bool := [true, true, true, true, true][i]?.getD false
theorem path_1_2 : RecordEdit 4 5 raw1 rule1 4 true word1_2 clock1_2 late1_2 false false := by
  exact verdict rule_1 word1_2 clock1_2 late1_2 false false rfl rfl rfl rfl
theorem base_1 : EqualOn 5 late1_0 (Base rule1 4 true) := by
  exact least rule_1 late1_0 rfl

def raw2 (i x : Nat) : Bool := ([[false, true, true, true, false], [true, false, false, false, true], [false, true, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
def rule2 (i : Nat) : Bool := [false, false, true, false, true][i]?.getD false
theorem rule_2 : ValidEdit 4 5 raw2 rule2 0 false := by
  exact valid 4 5 raw2 rule2 0 false rfl rfl
theorem price_2 : PriceReceipt 4 5 raw2 rule2 0 false 24 12 := by
  exact totals rule_2 24 12 rfl rfl
theorem edge_2 : 0 < 5 ∧ (Base rule2 0 false) 0=false ∧ Flips 4 5 raw2 rule2 0 false (Enlarge (Base rule2 0 false) 0)=true := by
  exact neighbor rule_2 0 rfl rfl rfl
def word2_0 (i : Nat) : Nat := [1, 2, 4, 0, 3, 5][i]?.getD 0
def clock2_0 (i : Nat) : Nat := [3, 0, 1, 4, 2, 5][i]?.getD 0
def late2_0 (i : Nat) : Bool := [false, false, true, false, true][i]?.getD false
theorem path_2_0 : RecordEdit 4 5 raw2 rule2 0 false word2_0 clock2_0 late2_0 false true := by
  exact verdict rule_2 word2_0 clock2_0 late2_0 false true rfl rfl rfl rfl
def word2_1 (i : Nat) : Nat := [2, 4, 0, 1, 3, 5][i]?.getD 0
def clock2_1 (i : Nat) : Nat := [2, 3, 0, 4, 1, 5][i]?.getD 0
def late2_1 (i : Nat) : Bool := [true, false, true, false, true][i]?.getD false
theorem path_2_1 : RecordEdit 4 5 raw2 rule2 0 false word2_1 clock2_1 late2_1 false true := by
  exact verdict rule_2 word2_1 clock2_1 late2_1 false true rfl rfl rfl rfl
def word2_2 (i : Nat) : Nat := [1, 2, 3, 4, 5, 0][i]?.getD 0
def clock2_2 (i : Nat) : Nat := [5, 0, 1, 2, 3, 4][i]?.getD 0
def late2_2 (i : Nat) : Bool := [false, false, false, false, false][i]?.getD false
theorem path_2_2 : RecordEdit 4 5 raw2 rule2 0 false word2_2 clock2_2 late2_2 true true := by
  exact verdict rule_2 word2_2 clock2_2 late2_2 true true rfl rfl rfl rfl
theorem base_2 : EqualOn 5 late2_0 (Base rule2 0 false) := by
  exact least rule_2 late2_0 rfl

def raw3 (i x : Nat) : Bool := ([[false, true, true, true, false], [true, false, false, false, true], [false, true, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
def rule3 (i : Nat) : Bool := [false, false, true, false, true][i]?.getD false
theorem rule_3 : ValidEdit 4 5 raw3 rule3 4 true := by
  exact valid 4 5 raw3 rule3 4 true rfl rfl
theorem price_3 : PriceReceipt 4 5 raw3 rule3 4 true 84 24 := by
  exact totals rule_3 84 24 rfl rfl
theorem edge_3 : 0 < 5 ∧ (Base rule3 4 true) 0=false ∧ Flips 4 5 raw3 rule3 4 true (Enlarge (Base rule3 4 true) 0)=true := by
  exact neighbor rule_3 0 rfl rfl rfl
def word3_0 (i : Nat) : Nat := [1, 2, 4, 5, 0, 3][i]?.getD 0
def clock3_0 (i : Nat) : Nat := [4, 0, 1, 5, 2, 3][i]?.getD 0
def late3_0 (i : Nat) : Bool := [false, false, true, false, false][i]?.getD false
theorem path_3_0 : RecordEdit 4 5 raw3 rule3 4 true word3_0 clock3_0 late3_0 true false := by
  exact verdict rule_3 word3_0 clock3_0 late3_0 true false rfl rfl rfl rfl
def word3_1 (i : Nat) : Nat := [2, 4, 5, 0, 1, 3][i]?.getD 0
def clock3_1 (i : Nat) : Nat := [3, 4, 0, 5, 1, 2][i]?.getD 0
def late3_1 (i : Nat) : Bool := [true, false, true, false, false][i]?.getD false
theorem path_3_1 : RecordEdit 4 5 raw3 rule3 4 true word3_1 clock3_1 late3_1 true false := by
  exact verdict rule_3 word3_1 clock3_1 late3_1 true false rfl rfl rfl rfl
def word3_2 (i : Nat) : Nat := [5, 1, 2, 4, 0, 3][i]?.getD 0
def clock3_2 (i : Nat) : Nat := [4, 1, 2, 5, 3, 0][i]?.getD 0
def late3_2 (i : Nat) : Bool := [false, false, true, false, false][i]?.getD false
theorem path_3_2 : RecordEdit 4 5 raw3 rule3 4 true word3_2 clock3_2 late3_2 true false := by
  exact verdict rule_3 word3_2 clock3_2 late3_2 true false rfl rfl rfl rfl
theorem base_3 : EqualOn 5 late3_0 (Base rule3 4 true) := by
  exact least rule_3 late3_0 rfl

def raw4 (i x : Nat) : Bool := ([[true, true, false, false, true], [false, false, true, true, false], [false, true, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
def rule4 (i : Nat) : Bool := [true, false, true, true, false][i]?.getD false
theorem rule_4 : ValidEdit 4 5 raw4 rule4 0 false := by
  exact valid 4 5 raw4 rule4 0 false rfl rfl
theorem price_4 : PriceReceipt 4 5 raw4 rule4 0 false 12 12 := by
  exact totals rule_4 12 12 rfl rfl
theorem edge_4 : NoExtra 4 5 raw4 rule4 0 false := by
  exact isolated price_4 rfl
def word4_0 (i : Nat) : Nat := [2, 5, 0, 1, 3, 4][i]?.getD 0
def clock4_0 (i : Nat) : Nat := [2, 3, 0, 4, 5, 1][i]?.getD 0
def late4_0 (i : Nat) : Bool := [true, false, true, true, false][i]?.getD false
theorem path_4_0 : RecordEdit 4 5 raw4 rule4 0 false word4_0 clock4_0 late4_0 false true := by
  exact verdict rule_4 word4_0 clock4_0 late4_0 false true rfl rfl rfl rfl
theorem base_4 : EqualOn 5 late4_0 (Base rule4 0 false) := by
  exact least rule_4 late4_0 rfl

def raw5 (i x : Nat) : Bool := ([[true, true, false, false, true], [false, false, true, true, false], [false, true, true, false, true], [false, false, false, true, true]][i]?.getD [])[x]?.getD false
def rule5 (i : Nat) : Bool := [true, false, true, true, false][i]?.getD false
theorem rule_5 : ValidEdit 4 5 raw5 rule5 0 true := by
  exact valid 4 5 raw5 rule5 0 true rfl rfl
theorem price_5 : PriceReceipt 4 5 raw5 rule5 0 true 12 12 := by
  exact totals rule_5 12 12 rfl rfl
theorem edge_5 : NoExtra 4 5 raw5 rule5 0 true := by
  exact isolated price_5 rfl
def word5_0 (i : Nat) : Nat := [1, 2, 5, 0, 3, 4][i]?.getD 0
def clock5_0 (i : Nat) : Nat := [3, 0, 1, 4, 5, 2][i]?.getD 0
def late5_0 (i : Nat) : Bool := [false, false, true, true, false][i]?.getD false
theorem path_5_0 : RecordEdit 4 5 raw5 rule5 0 true word5_0 clock5_0 late5_0 true false := by
  exact verdict rule_5 word5_0 clock5_0 late5_0 true false rfl rfl rfl rfl
theorem base_5 : EqualOn 5 late5_0 (Base rule5 0 true) := by
  exact least rule_5 late5_0 rfl

def raw6 (i x : Nat) : Bool := ([[true, true, false], [true, false, true], [false, true, true]][i]?.getD [])[x]?.getD false
def rule6 (i : Nat) : Bool := [true, true, false][i]?.getD false
theorem rule_6 : ValidEdit 3 3 raw6 rule6 0 false := by
  exact valid 3 3 raw6 rule6 0 false rfl rfl
theorem price_6 : PriceReceipt 3 3 raw6 rule6 0 false 2 2 := by
  exact totals rule_6 2 2 rfl rfl
theorem edge_6 : NoExtra 3 3 raw6 rule6 0 false := by
  exact isolated price_6 rfl
def word6_0 (i : Nat) : Nat := [3, 0, 1, 2][i]?.getD 0
def clock6_0 (i : Nat) : Nat := [1, 2, 3, 0][i]?.getD 0
def late6_0 (i : Nat) : Bool := [true, true, false][i]?.getD false
theorem path_6_0 : RecordEdit 3 3 raw6 rule6 0 false word6_0 clock6_0 late6_0 false true := by
  exact verdict rule_6 word6_0 clock6_0 late6_0 false true rfl rfl rfl rfl
def word6_1 (i : Nat) : Nat := [3, 0, 1, 2][i]?.getD 0
def clock6_1 (i : Nat) : Nat := [1, 2, 3, 0][i]?.getD 0
def late6_1 (i : Nat) : Bool := [true, true, false][i]?.getD false
theorem path_6_1 : RecordEdit 3 3 raw6 rule6 0 false word6_1 clock6_1 late6_1 false true := by
  exact verdict rule_6 word6_1 clock6_1 late6_1 false true rfl rfl rfl rfl
theorem base_6 : EqualOn 3 late6_0 (Base rule6 0 false) := by
  exact least rule_6 late6_0 rfl

def raw7 (i x : Nat) : Bool := ([[true, true, false, false], [false, false, true, true]][i]?.getD [])[x]?.getD false
def rule7 (i : Nat) : Bool := [true, false, true, false][i]?.getD false
theorem rule_7 : ValidEdit 2 4 raw7 rule7 0 false := by
  exact valid 2 4 raw7 rule7 0 false rfl rfl
theorem price_7 : PriceReceipt 2 4 raw7 rule7 0 false 4 4 := by
  exact totals rule_7 4 4 rfl rfl
theorem edge_7 : NoExtra 2 4 raw7 rule7 0 false := by
  exact isolated price_7 rfl
def word7_0 (i : Nat) : Nat := [2, 4, 0, 1, 3][i]?.getD 0
def clock7_0 (i : Nat) : Nat := [2, 3, 0, 4, 1][i]?.getD 0
def late7_0 (i : Nat) : Bool := [true, false, true, false][i]?.getD false
theorem path_7_0 : RecordEdit 2 4 raw7 rule7 0 false word7_0 clock7_0 late7_0 false true := by
  exact verdict rule_7 word7_0 clock7_0 late7_0 false true rfl rfl rfl rfl
theorem base_7 : EqualOn 4 late7_0 (Base rule7 0 false) := by
  exact least rule_7 late7_0 rfl

def raw8 (i x : Nat) : Bool := ([[true, true, false, false], [false, false, true, true]][i]?.getD [])[x]?.getD false
def rule8 (i : Nat) : Bool := [true, false, true, false][i]?.getD false
theorem rule_8 : ValidEdit 2 4 raw8 rule8 2 true := by
  exact valid 2 4 raw8 rule8 2 true rfl rfl
theorem price_8 : PriceReceipt 2 4 raw8 rule8 2 true 10 6 := by
  exact totals rule_8 10 6 rfl rfl
theorem edge_8 : 1 < 4 ∧ (Base rule8 2 true) 1=false ∧ Flips 2 4 raw8 rule8 2 true (Enlarge (Base rule8 2 true) 1)=true := by
  exact neighbor rule_8 1 rfl rfl rfl
def word8_0 (i : Nat) : Nat := [2, 3, 4, 0, 1][i]?.getD 0
def clock8_0 (i : Nat) : Nat := [3, 4, 0, 1, 2][i]?.getD 0
def late8_0 (i : Nat) : Bool := [true, false, false, false][i]?.getD false
theorem path_8_0 : RecordEdit 2 4 raw8 rule8 2 true word8_0 clock8_0 late8_0 true false := by
  exact verdict rule_8 word8_0 clock8_0 late8_0 true false rfl rfl rfl rfl
def word8_1 (i : Nat) : Nat := [3, 4, 0, 1, 2][i]?.getD 0
def clock8_1 (i : Nat) : Nat := [2, 3, 4, 0, 1][i]?.getD 0
def late8_1 (i : Nat) : Bool := [true, true, false, false][i]?.getD false
theorem path_8_1 : RecordEdit 2 4 raw8 rule8 2 true word8_1 clock8_1 late8_1 true false := by
  exact verdict rule_8 word8_1 clock8_1 late8_1 true false rfl rfl rfl rfl
theorem base_8 : EqualOn 4 late8_0 (Base rule8 2 true) := by
  exact least rule_8 late8_0 rfl

def raw9 (i x : Nat) : Bool := ([[true]][i]?.getD [])[x]?.getD false
def rule9 (i : Nat) : Bool := [true][i]?.getD false
theorem rule_9 : ValidEdit 1 1 raw9 rule9 0 true := by
  exact valid 1 1 raw9 rule9 0 true rfl rfl
theorem price_9 : PriceReceipt 1 1 raw9 rule9 0 true 1 1 := by
  exact totals rule_9 1 1 rfl rfl
theorem edge_9 : NoExtra 1 1 raw9 rule9 0 true := by
  exact isolated price_9 rfl
def word9_0 (i : Nat) : Nat := [1, 0][i]?.getD 0
def clock9_0 (i : Nat) : Nat := [1, 0][i]?.getD 0
def late9_0 (i : Nat) : Bool := [false][i]?.getD false
theorem path_9_0 : RecordEdit 1 1 raw9 rule9 0 true word9_0 clock9_0 late9_0 true false := by
  exact verdict rule_9 word9_0 clock9_0 late9_0 true false rfl rfl rfl rfl
def word9_1 (i : Nat) : Nat := [1, 0][i]?.getD 0
def clock9_1 (i : Nat) : Nat := [1, 0][i]?.getD 0
def late9_1 (i : Nat) : Bool := [false][i]?.getD false
theorem path_9_1 : RecordEdit 1 1 raw9 rule9 0 true word9_1 clock9_1 late9_1 true false := by
  exact verdict rule_9 word9_1 clock9_1 late9_1 true false rfl rfl rfl rfl
theorem base_9 : EqualOn 1 late9_0 (Base rule9 0 true) := by
  exact least rule_9 late9_0 rfl

def raw10 (i x : Nat) : Bool := ([][i]?.getD [])[x]?.getD false
def rule10 (i : Nat) : Bool := [][i]?.getD false
theorem rule_10 : ValidEdit 0 0 raw10 rule10 0 false := by
  exact valid 0 0 raw10 rule10 0 false rfl rfl
theorem price_10 : PriceReceipt 0 0 raw10 rule10 0 false 1 1 := by
  exact totals rule_10 1 1 rfl rfl
theorem edge_10 : NoExtra 0 0 raw10 rule10 0 false := by
  exact isolated price_10 rfl
def word10_0 (i : Nat) : Nat := [0][i]?.getD 0
def clock10_0 (i : Nat) : Nat := [0][i]?.getD 0
def late10_0 (i : Nat) : Bool := [][i]?.getD false
theorem path_10_0 : RecordEdit 0 0 raw10 rule10 0 false word10_0 clock10_0 late10_0 false true := by
  exact verdict rule_10 word10_0 clock10_0 late10_0 false true rfl rfl rfl rfl
def word10_1 (i : Nat) : Nat := [0][i]?.getD 0
def clock10_1 (i : Nat) : Nat := [0][i]?.getD 0
def late10_1 (i : Nat) : Bool := [][i]?.getD false
theorem path_10_1 : RecordEdit 0 0 raw10 rule10 0 false word10_1 clock10_1 late10_1 false true := by
  exact verdict rule_10 word10_1 clock10_1 late10_1 false true rfl rfl rfl rfl
theorem base_10 : EqualOn 0 late10_0 (Base rule10 0 false) := by
  exact least rule_10 late10_0 rfl

def raw11 (i x : Nat) : Bool := ([[true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false], [true, true, false, false, false], [false, true, true, false, false], [true, true, true, false, false]][i]?.getD [])[x]?.getD false
def rule11 (i : Nat) : Bool := [true, true, true, false, false][i]?.getD false
theorem rule_11 : ValidEdit 6 5 raw11 rule11 1 true := by
  exact valid 6 5 raw11 rule11 1 true rfl rfl
theorem price_11 : PriceReceipt 6 5 raw11 rule11 1 true 60 12 := by
  exact totals rule_11 60 12 rfl rfl
theorem edge_11 : 3 < 5 ∧ (Base rule11 1 true) 3=false ∧ Flips 6 5 raw11 rule11 1 true (Enlarge (Base rule11 1 true) 3)=true := by
  exact neighbor rule_11 3 rfl rfl rfl
def word11_0 (i : Nat) : Nat := [2, 4, 5, 0, 1, 3][i]?.getD 0
def clock11_0 (i : Nat) : Nat := [3, 4, 0, 5, 1, 2][i]?.getD 0
def late11_0 (i : Nat) : Bool := [true, false, true, false, false][i]?.getD false
theorem path_11_0 : RecordEdit 6 5 raw11 rule11 1 true word11_0 clock11_0 late11_0 true false := by
  exact verdict rule_11 word11_0 clock11_0 late11_0 true false rfl rfl rfl rfl
def word11_1 (i : Nat) : Nat := [2, 5, 0, 1, 3, 4][i]?.getD 0
def clock11_1 (i : Nat) : Nat := [2, 3, 0, 4, 5, 1][i]?.getD 0
def late11_1 (i : Nat) : Bool := [true, false, true, true, false][i]?.getD false
theorem path_11_1 : RecordEdit 6 5 raw11 rule11 1 true word11_1 clock11_1 late11_1 true false := by
  exact verdict rule_11 word11_1 clock11_1 late11_1 true false rfl rfl rfl rfl
theorem base_11 : EqualOn 5 late11_0 (Base rule11 1 true) := by
  exact least rule_11 late11_0 rfl
