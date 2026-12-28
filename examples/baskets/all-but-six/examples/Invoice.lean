import WarningFile
open RunNames LineItems EveryQuote DecisionTime SlotRepair WarningFile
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

private theorem eq_size {n : Nat} {s t : Mark} (e : ∀i,i<n → s i=t i) :
    size n s=size n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [size,size,e n (Nat.lt_succ_self _),ih (fun i l => e i (Nat.lt_succ_of_lt l))]

private theorem eq_any {n : Nat} {s t : Mark} (e : ∀i,i<n → s i=t i) :
    anyIndex n s=anyIndex n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [anyIndex,anyIndex,e n (Nat.lt_succ_self _),ih (fun i l => e i (Nat.lt_succ_of_lt l))]

private theorem same_score {k n w l u p a} (e : ∀i,i<n → l i=u i) :
    Score k n w l p a=Score k n w u p a := by
  have f : Free n l=Free n u := congrArg (minus n) (eq_size e)
  have b : Blocked n w l=Blocked n w u := by
    apply eq_any;intro i h;rw [e i h]
  have g : Gaps k n w l=Gaps k n w u := by
    apply eq_size;intro x _
    unfold Skip;apply congrArg notB;apply eq_any;intro i h;rw [e i h]
  unfold Score;rw [b,f,g]

def enabled (n : Nat) (l : Mark) (mode : Bool) (p : Nat) :=
  !mode || !below (Free n l) p

private theorem enabled_iff (n l mode p) :
    enabled n l mode p=true ↔ (mode=true → p≤Free n l) := by
  cases mode
  · simp [enabled]
  · by_cases h : Free n l<p
    · simp [enabled,below,h] <;> omega
    · simp [enabled,below,h] <;> omega

def TestCases (k n : Nat) (w : View) (mode : Bool) (hit : Mark) (locks : Menu) (r a : View) :=
  ∀z,z<16 → hit z=true → Run k n w mode z (locks z) (r z) (a z)

def goodCases (k n : Nat) (w : View) (mode : Bool) (hit : Mark) (locks : Menu) (r a : View) :=
  allTests 16 (fun z => !hit z ||
    (below (r z) (n+1) && below (a z) (k+1) && enabled n (locks z) mode (r z) &&
     sameN (Score k n w (locks z) (r z) (a z)) z))

theorem attest (k n : Nat) (w : View) (mode : Bool) (hit : Mark) (locks : Menu) (r a : View)
    (ok : goodCases k n w mode hit locks r a=true) : TestCases k n w mode hit locks r a := by
  intro z l on
  have h := (allTests_iff _ _).mp ok z l
  simp only [on,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
  obtain ⟨⟨⟨x,y⟩,v⟩,score⟩ := h
  exact ⟨⟨Nat.le_of_lt_succ (of_decide_eq_true x),Nat.le_of_lt_succ (of_decide_eq_true y),
    (enabled_iff _ _ _ _).mp v⟩,show Score _ _ _ _ _ _=z from of_decide_eq_true score⟩

def covered (k n : Nat) (w : View) (mode : Bool) (hit : Mark) :=
  cube n (fun l => allTests (n+1) (fun p =>
    !enabled n l mode p || allTests (k+1) (fun a => hit (Score k n w l p a))))

def SoundList (k n : Nat) (w : View) (mode : Bool) (hit : Mark) :=
  ∀z,z<16 → (Reach k n w mode z ↔ hit z=true)

theorem exactList {k n w mode hit locks r a}
    (tests : TestCases k n w mode hit locks r a) (yes : covered k n w mode hit=true) :
    SoundList k n w mode hit := by
  intro z bound
  constructor
  · rintro ⟨l,p,b,⟨g,t,cap⟩,eq⟩
    obtain ⟨u,e,x⟩ := cube_ok n _ yes l
    have f : Free n l=Free n u := congrArg (minus n) (eq_size e)
    have ok := (enabled_iff n u mode p).mpr (fun h => by rw [← f];exact cap h)
    have h := (allTests_iff _ _).mp x p (Nat.lt_succ_of_le g)
    rw [ok] at h
    have s : Score k n w u p b=z := Eq.trans (same_score e).symm eq
    rw [← s]
    exact (allTests_iff (k+1) (fun b => hit (Score k n w u p b))).mp h b (Nat.lt_succ_of_le t)
  · exact fun h => ⟨_,_,_,tests z bound h⟩

theorem verdict {k n w mode hit} (table : SoundList k n w mode hit) (q : Bool)
    (bits : (hit 2 && hit 7 && hit 9)=q) : EveryCode k n w mode ↔ q=true := by
  have x : Reach k n w mode two ↔ hit 2=true := table 2 (by decide)
  have y : Reach k n w mode Seven ↔ hit 7=true := table 7 (by decide)
  have z : Reach k n w mode Nine ↔ hit 9=true := table 9 (by decide)
  apply Iff.trans (gate_law _ _ _ _)
  unfold Probes both
  rw [x,y,z,← bits,Bool.and_eq_true,Bool.and_eq_true]
  exact and_assoc.symm

def raw0 (i : Nat) : Nat := [0, 0, 4, 4][i]?.getD 0
def hit0 (i : Nat) : Bool := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true][i]?.getD false
def pins0 (i x : Nat) : Bool := ([[false, false, false, false], [true, false, false, false], [false, false, true, true], [true, true, false, false], [false, false, false, false], [true, false, false, false], [], [true, true, true, true], [false, false, false, false], [true, false, false, false], [false, false, true, true], [true, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, true, true], [true, true, false, false]][i]?.getD [])[x]?.getD false
def check0 (i : Nat) : Nat := [2, 2, 3, 3, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 0, 0][i]?.getD 0
def plus0 (i : Nat) : Nat := [1, 1, 0, 0, 3, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
theorem positive_0 : TestCases 3 4 raw0 false hit0 pins0 check0 plus0 := by
  exact attest 3 4 raw0 false hit0 pins0 check0 plus0 rfl
theorem closure_0 : SoundList 3 4 raw0 false hit0 := by
  exact exactList positive_0 rfl
theorem full_0 : EveryCode 3 4 raw0 false ↔ true=true := by
  exact verdict closure_0 true rfl

def raw1 (i : Nat) : Nat := [0, 0, 4, 4][i]?.getD 0
def hit1 (i : Nat) : Bool := [true, true, false, false, true, true, false, false, true, true, true, true, true, true, true, true][i]?.getD false
def pins1 (i x : Nat) : Bool := ([[false, false, false, false], [true, false, false, false], [], [], [false, false, false, false], [true, false, false, false], [], [], [false, false, false, false], [true, false, false, false], [false, false, true, true], [true, true, false, false], [false, false, false, false], [true, false, false, false], [false, false, true, true], [true, true, false, false]][i]?.getD [])[x]?.getD false
def check1 (i : Nat) : Nat := [2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0][i]?.getD 0
def plus1 (i : Nat) : Nat := [1, 1, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
theorem positive_1 : TestCases 3 4 raw1 true hit1 pins1 check1 plus1 := by
  exact attest 3 4 raw1 true hit1 pins1 check1 plus1 rfl
theorem closure_1 : SoundList 3 4 raw1 true hit1 := by
  exact exactList positive_1 rfl
theorem full_1 : EveryCode 3 4 raw1 true ↔ false=true := by
  exact verdict closure_1 false rfl

def raw2 (i : Nat) : Nat := [0, 0, 1, 5, 5][i]?.getD 0
def hit2 (i : Nat) : Bool := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true][i]?.getD false
def pins2 (i x : Nat) : Bool := ([[false, false, false, false, false], [true, false, false, false, false], [false, false, false, true, true], [true, true, false, false, false], [false, false, false, false, false], [true, false, false, false, false], [], [true, true, false, true, true], [false, false, false, false, false], [true, false, false, false, false], [false, false, false, true, true], [true, true, false, false, false], [false, false, false, false, false], [true, false, false, false, false], [false, false, false, true, true], [true, true, false, false, false]][i]?.getD [])[x]?.getD false
def check2 (i : Nat) : Nat := [2, 2, 3, 3, 0, 0, 0, 1, 2, 2, 2, 2, 0, 0, 0, 0][i]?.getD 0
def plus2 (i : Nat) : Nat := [1, 1, 0, 0, 3, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
theorem positive_2 : TestCases 4 5 raw2 true hit2 pins2 check2 plus2 := by
  exact attest 4 5 raw2 true hit2 pins2 check2 plus2 rfl
theorem closure_2 : SoundList 4 5 raw2 true hit2 := by
  exact exactList positive_2 rfl
theorem full_2 : EveryCode 4 5 raw2 true ↔ true=true := by
  exact verdict closure_2 true rfl

def raw3 (i : Nat) : Nat := [0, 0, 1, 1, 5][i]?.getD 0
def hit3 (i : Nat) : Bool := [true, true, false, true, true, true, false, false, true, true, true, true, true, true, true, true][i]?.getD false
def pins3 (i x : Nat) : Bool := ([[false, false, false, false, false], [true, false, false, false, false], [], [true, true, false, false, false], [false, false, false, false, false], [true, false, false, false, false], [], [], [false, false, false, false, false], [true, false, false, false, false], [false, false, true, true, true], [true, true, false, false, false], [false, false, false, false, false], [true, false, false, false, false], [false, false, true, true, true], [true, true, false, false, false]][i]?.getD [])[x]?.getD false
def check3 (i : Nat) : Nat := [2, 2, 0, 3, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0][i]?.getD 0
def plus3 (i : Nat) : Nat := [1, 1, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
theorem positive_3 : TestCases 4 5 raw3 true hit3 pins3 check3 plus3 := by
  exact attest 4 5 raw3 true hit3 pins3 check3 plus3 rfl
theorem closure_3 : SoundList 4 5 raw3 true hit3 := by
  exact exactList positive_3 rfl
theorem full_3 : EveryCode 4 5 raw3 true ↔ false=true := by
  exact verdict closure_3 false rfl

def raw4 (i : Nat) : Nat := [1, 1, 2, 0][i]?.getD 0
def hit4 (i : Nat) : Bool := [true, true, true, true, true, true, false, false, true, false, true, true, true, true, true, true][i]?.getD false
def pins4 (i x : Nat) : Bool := ([[false, false, false, false], [false, false, false, true], [true, true, false, false], [false, false, false, true], [false, false, false, false], [false, false, false, true], [], [], [false, false, false, false], [], [true, true, false, false], [false, false, false, true], [false, false, false, false], [false, false, false, true], [true, true, false, false], [false, false, false, true]][i]?.getD [])[x]?.getD false
def check4 (i : Nat) : Nat := [1, 1, 2, 2, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0][i]?.getD 0
def plus4 (i : Nat) : Nat := [1, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0][i]?.getD 0
theorem positive_4 : TestCases 4 4 raw4 true hit4 pins4 check4 plus4 := by
  exact attest 4 4 raw4 true hit4 pins4 check4 plus4 rfl
theorem closure_4 : SoundList 4 4 raw4 true hit4 := by
  exact exactList positive_4 rfl
theorem full_4 : EveryCode 4 4 raw4 true ↔ false=true := by
  exact verdict closure_4 false rfl

def raw5 (i : Nat) : Nat := [][i]?.getD 0
def hit5 (i : Nat) : Bool := [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false][i]?.getD false
def pins5 (i x : Nat) : Bool := ([[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []][i]?.getD [])[x]?.getD false
def check5 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def plus5 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
theorem positive_5 : TestCases 0 0 raw5 true hit5 pins5 check5 plus5 := by
  exact attest 0 0 raw5 true hit5 pins5 check5 plus5 rfl
theorem closure_5 : SoundList 0 0 raw5 true hit5 := by
  exact exactList positive_5 rfl
theorem full_5 : EveryCode 0 0 raw5 true ↔ false=true := by
  exact verdict closure_5 false rfl

def raw6 (i : Nat) : Nat := [1, 2][i]?.getD 0
def hit6 (i : Nat) : Bool := [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false][i]?.getD false
def pins6 (i x : Nat) : Bool := ([[false, false], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []][i]?.getD [])[x]?.getD false
def check6 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def plus6 (i : Nat) : Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
theorem positive_6 : TestCases 2 2 raw6 false hit6 pins6 check6 plus6 := by
  exact attest 2 2 raw6 false hit6 pins6 check6 plus6 rfl
theorem closure_6 : SoundList 2 2 raw6 false hit6 := by
  exact exactList positive_6 rfl
theorem full_6 : EveryCode 2 2 raw6 false ↔ false=true := by
  exact verdict closure_6 false rfl

def raw7 (i : Nat) : Nat := [0][i]?.getD 0
def hit7 (i : Nat) : Bool := [true, true, false, true, true, true, false, false, false, false, false, false, true, false, false, true][i]?.getD false
def pins7 (i x : Nat) : Bool := ([[false], [true], [], [true], [false], [true], [], [], [], [], [], [], [false], [], [], [true]][i]?.getD [])[x]?.getD false
def check7 (i : Nat) : Nat := [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
def plus7 (i : Nat) : Nat := [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
theorem positive_7 : TestCases 1 1 raw7 false hit7 pins7 check7 plus7 := by
  exact attest 1 1 raw7 false hit7 pins7 check7 plus7 rfl
theorem closure_7 : SoundList 1 1 raw7 false hit7 := by
  exact exactList positive_7 rfl
theorem full_7 : EveryCode 1 1 raw7 false ↔ false=true := by
  exact verdict closure_7 false rfl

def raw8 (i : Nat) : Nat := [0, 0, 4][i]?.getD 0
def hit8 (i : Nat) : Bool := [true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true][i]?.getD false
def pins8 (i x : Nat) : Bool := ([[false, false, false], [true, false, false], [false, false, true], [true, false, false], [false, false, false], [true, false, false], [], [true, true, true], [false, false, false], [], [false, false, true], [true, false, false], [false, false, false], [true, false, false], [false, false, true], [true, false, false]][i]?.getD [])[x]?.getD false
def check8 (i : Nat) : Nat := [2, 2, 3, 3, 0, 0, 0, 1, 2, 0, 2, 2, 0, 0, 0, 0][i]?.getD 0
def plus8 (i : Nat) : Nat := [1, 1, 0, 0, 3, 3, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0][i]?.getD 0
theorem positive_8 : TestCases 3 3 raw8 false hit8 pins8 check8 plus8 := by
  exact attest 3 3 raw8 false hit8 pins8 check8 plus8 rfl
theorem closure_8 : SoundList 3 3 raw8 false hit8 := by
  exact exactList positive_8 rfl
theorem full_8 : EveryCode 3 3 raw8 false ↔ false=true := by
  exact verdict closure_8 false rfl

def raw9 (i : Nat) : Nat := [6, 1, 1, 0, 0, 6][i]?.getD 0
def hit9 (i : Nat) : Bool := [true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true][i]?.getD false
def pins9 (i x : Nat) : Bool := ([[false, false, false, false, false, false], [false, false, false, true, false, false], [true, false, false, false, false, true], [false, false, false, true, true, false], [false, false, false, false, false, false], [false, false, false, true, false, false], [], [], [false, false, false, false, false, false], [false, false, false, true, false, false], [true, false, false, false, false, true], [false, false, false, true, true, false], [false, false, false, false, false, false], [false, false, false, true, false, false], [true, false, false, false, false, true], [false, false, false, true, true, false]][i]?.getD [])[x]?.getD false
def check9 (i : Nat) : Nat := [2, 2, 4, 4, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0][i]?.getD 0
def plus9 (i : Nat) : Nat := [2, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0][i]?.getD 0
theorem positive_9 : TestCases 5 6 raw9 true hit9 pins9 check9 plus9 := by
  exact attest 5 6 raw9 true hit9 pins9 check9 plus9 rfl
theorem closure_9 : SoundList 5 6 raw9 true hit9 := by
  exact exactList positive_9 rfl
theorem full_9 : EveryCode 5 6 raw9 true ↔ false=true := by
  exact verdict closure_9 false rfl
