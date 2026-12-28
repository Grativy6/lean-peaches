import Rarest
open RunNames LineItems EveryQuote DecisionTime SlotRepair WarningFile Rarest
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

def TallySheet (k n : Nat) (w freq : View) (b m s : Nat) (nine : Bool) :=
  (∀i,i<k → Multiplicity n w i=freq i) ∧ Bad n w=b ∧ Missing k n w=m ∧
  n=(k-m)+b+s ∧ (Reach k n w lit Nine ↔ nine=true)

theorem checkSheet (k n : Nat) (w freq : View) (b m s : Nat) (nine : Bool)
    (counts : allTests k (fun i => sameN (Multiplicity n w i) (freq i))=true)
    (bad : Bad n w=b) (missing : Missing k n w=m) (spare : n=(k-m)+b+s)
    (flag : (below 0 b && below b m && !below (n+m) (k+b+2))=nine) :
    TallySheet k n w freq b m s nine := by
  refine ⟨fun i l => of_decide_eq_true ((allTests_iff _ _).mp counts i l),bad,missing,spare,?_⟩
  apply Iff.trans (Rarest.nine_law _ _ _)
  unfold both ltN leN zero addN two
  rw [bad,missing,← flag,Bool.and_eq_true,Bool.and_eq_true]
  unfold below; simp only [decide_eq_true_iff,Bool.not_eq_true']
  by_cases h : n+m<k+b+2 <;> simp [h] <;> omega

theorem minimum (k n : Nat) (w : View) (x c : Nat)
    (pos : below x k=true) (copies : Multiplicity n w x=c) (seen : below 0 c=true)
    (best : allTests k (fun i => sameN (Multiplicity n w i) 0 || !below (Multiplicity n w i) c)=true) :
    Lightest k n w x ∧ Multiplicity n w x=c := by
  have e : x<k := of_decide_eq_true pos
  have v : 0<c := of_decide_eq_true seen
  refine ⟨⟨⟨e,show 0<Multiplicity n w x by omega⟩,?_⟩,copies⟩
  rintro i ⟨l,z⟩
  change 0<Multiplicity n w i at z
  have f := (allTests_iff _ _).mp best _ l
  rcases (Bool.or_eq_true _ _).mp f with y|y
  · have bad : Multiplicity n w i=0 := of_decide_eq_true y;omega
  · have h : below (Multiplicity n w i) c=false := by simpa using y
    have r : ¬Multiplicity n w i<c := of_decide_eq_false h
    unfold leN;omega

def Bounds (k n : Nat) (w : View) (h : Bool) (b t m : Nat) :=
  Missing k n w=m ∧ (Reach k n w lit (Alarm h) ↔ b≤t) ∧
  (∀i,Band k n w h i ↔ b≤i ∧ i≤t) ∧
  (∀p a,Within k n w h p a ↔ b≤min p t ∧ m≤min p t+a)

theorem limits {k n w x c} (r : Lightest k n w x ∧ Multiplicity n w x=c)
    (h : Bool) (b t m : Nat)
    (lower : Charge n w h x=b) (upper : Ceiling k n w h=t) (miss : Missing k n w=m) :
    Bounds k n w h b t m := by
  have range (i : Nat) : Band k n w h i ↔ b≤i ∧ i≤t := by
    rw [← lower,← upper];exact interval_law _ _ _ _ _ _ r.1
  refine ⟨miss,?_,range,?_⟩
  · constructor
    · intro e
      obtain ⟨y,g⟩ := (Rarest.reach_law _ _ _ _).mp e
      obtain ⟨l,u⟩ := (range _).mp ⟨y,g⟩
      exact Nat.le_trans l u
    · intro e
      obtain ⟨v,y⟩ := (range b).mpr ⟨Nat.le_refl _,e⟩
      obtain ⟨l,g,_⟩ := (Rarest.build_law _ _ _ _ _ _ y)
      exact ⟨l,_,_,g⟩
  · intro p a;rw [← lower,← upper,← miss]
    exact Rarest.budget_law _ _ _ _ _ _ _ r.1

theorem noKind (k n : Nat) (w : View) (h : Bool) (miss : Missing k n w=k) :
    Bounds k n w h 1 0 k := by
  have no := Rarest.empty_law k n w miss h
  have bad : ¬(∃i,Band k n w h i) := by
    rintro ⟨i,x,r⟩
    obtain ⟨l,g,_⟩ := Rarest.build_law _ _ _ _ _ _ r
    exact no ⟨l,_,_,g⟩
  refine ⟨miss,⟨fun y => False.elim (no y),fun h => by omega⟩,?_,?_⟩
  · intro i;exact ⟨fun h => False.elim (bad ⟨i,h⟩),by omega⟩
  · intro p a
    constructor
    · rintro ⟨l,i,j,r,_⟩;exact False.elim (no ⟨l,i,j,r⟩)
    · omega

theorem complete {k n w freq bad m spare nine b t d e}
    (file : TallySheet k n w freq bad m spare nine)
    (twoBounds : Bounds k n w false b t m)
    (sevenBounds : Bounds k n w true d e m)
    (isTwo isSeven full : Bool)
    (low : (!below t b)=isTwo) (high : (!below e d)=isSeven)
    (f : (isTwo && isSeven && nine)=full) :
    (Reach k n w lit two ↔ isTwo=true) ∧ (Reach k n w lit Seven ↔ isSeven=true) ∧
    (EveryCode k n w lit ↔ full=true) := by
  have a : Reach k n w lit two ↔ isTwo=true := by
    apply Iff.trans twoBounds.2.1
    rw [← low];unfold below;by_cases z : t<b <;> simp [z] <;> omega
  have u : Reach k n w lit Seven ↔ isSeven=true := by
    apply Iff.trans sevenBounds.2.1
    rw [← high];unfold below;by_cases z : e<d <;> simp [z] <;> omega
  refine ⟨a,u,?_⟩
  apply Iff.trans (gate_law _ _ _ _)
  unfold Probes both
  rw [a,u,file.2.2.2.2,← f,Bool.and_eq_true,Bool.and_eq_true]
  exact and_assoc.symm

def ChoiceClaim (k n : Nat) (w : View) (h : Bool) (p a lo hi : Nat) (ok : Bool) :=
  (Within k n w h p a ↔ ok=true) ∧
  (∀i j,(Mix k n w h i j ∧ i+j=Missing k n w ∧ i≤p ∧ j≤a) ↔
     (lo≤i ∧ i≤hi ∧ i+j=Missing k n w)) ∧
  (∀i j,Mix k n w h i j → i+j≥Missing k n w)

theorem checkChoice {k n w h b t m} (interval : Bounds k n w h b t m)
    (p a lo hi : Nat) (ok : Bool)
    (left : max b (m-a)=lo) (upper : min p t=hi) (fits : (!below hi lo)=ok) :
    ChoiceClaim k n w h p a lo hi ok := by
  obtain ⟨miss,_,band,total⟩ := interval
  refine ⟨?_,?_,?_⟩
  · rw [total,← fits];unfold below
    by_cases y : hi<lo <;> simp [y] <;> omega
  · intro i j
    have v : Mix k n w h i j ∧ i+j=Missing k n w ↔
        Band k n w h i ∧ i+j=Missing k n w := band_law _ _ _ _ _ _
    rw [band] at v
    constructor
    · rintro ⟨hit,eq,g,l⟩
      obtain ⟨⟨r,s⟩,_⟩ := v.mp ⟨hit,eq⟩;omega
    · rintro ⟨r,s,eq⟩
      exact ⟨(v.mpr ⟨by omega,eq⟩).1,eq,by omega,by omega⟩
  · rintro i j ⟨l,r⟩;exact (source_law _ _ _ _ _ _ _ r).2.1

theorem checkRun (k n : Nat) (w : View) (h : Bool) (p a lo hi j : Nat) (l : Mark)
    (choice : ChoiceClaim k n w h p a lo hi true)
    (cap : below n lo=false) (available : below (Free n l) lo=false)
    (add : below k j=false) (score : Score k n w l lo j=Alarm h)
    (cost : lo+j=Missing k n w) :
    Run k n w lit (Alarm h) l lo j ∧ lo≤p ∧ j≤a ∧
      (∀i u, Mix k n w h i u → i≤p → u≤a → lo≤i) := by
  have yes : Run k n w lit (Alarm h) l lo j :=
    ⟨⟨Nat.le_of_not_lt (of_decide_eq_false cap),Nat.le_of_not_lt (of_decide_eq_false add),
     fun _ => Nat.le_of_not_lt (of_decide_eq_false available)⟩,score⟩
  have minv : Within k n w h p a := choice.1.mpr rfl
  obtain ⟨x,⟨y,r⟩,g,z⟩ := (within_law _ _ _ _ _ _).mp minv
  obtain ⟨u,b,_⟩ := build_law _ _ _ _ _ _ r
  have m : x≤Missing k n w := r.2.2.1
  change Missing k n w≤x+a at z
  have test := (choice.2.1 x (Missing k n w-x)).mp ⟨⟨u,b⟩,by omega,g,by omega⟩
  have t := (choice.2.1 lo j).mpr ⟨Nat.le_refl _,Nat.le_trans test.1 test.2.1,cost⟩
  refine ⟨yes,t.2.2.1,t.2.2.2,?_⟩
  rintro i v ⟨mask,run⟩ small enough
  obtain ⟨⟨a1,g1⟩,bound,_⟩ := source_law _ _ _ _ _ _ _ run
  have route := charge_law _ _ _ _ _ _ _ _ run g1
  obtain ⟨m1,w1,_⟩ := build_law _ _ _ _ _ _ route
  change Missing k n w≤i+v at bound
  let z1 := min i (Missing k n w)
  have good : Mix k n w h z1 (Missing k n w-z1) := ⟨m1,w1⟩
  have witness := (choice.2.1 z1 (Missing k n w-z1)).mp
    ⟨good,by unfold z1;omega,by unfold z1;omega,by unfold z1;omega⟩
  exact Nat.le_trans witness.1 (Nat.min_le_left _ _)

def raw0 (i : Nat) : Nat := [0, 0, 1, 5, 5][i]?.getD 0
def freq0 (i : Nat) : Nat := [1, 0, 0, 0][i]?.getD 0
theorem file_0 : TallySheet 4 5 raw0 freq0 2 3 2 true := by
  exact checkSheet 4 5 raw0 freq0 2 3 2 true rfl rfl rfl rfl rfl
theorem least_0 : Lightest 4 5 raw0 0 ∧ Multiplicity 5 raw0 0=1 := by
  exact minimum 4 5 raw0 0 1 rfl rfl rfl rfl
theorem two_0 : Bounds 4 5 raw0 false 3 3 3 := by
  exact limits least_0 false 3 3 3 rfl rfl rfl
theorem seven_0 : Bounds 4 5 raw0 true 1 1 3 := by
  exact limits least_0 true 1 1 3 rfl rfl rfl
theorem all_0 : (Reach 4 5 raw0 lit two ↔ true=true) ∧ (Reach 4 5 raw0 lit Seven ↔ true=true) ∧ (EveryCode 4 5 raw0 lit ↔ true=true) := by
  exact complete file_0 two_0 seven_0 true true true rfl rfl rfl
theorem choice_0 : ChoiceClaim 4 5 raw0 true 1 2 1 1 true := by
  exact checkChoice seven_0 1 2 1 1 true rfl rfl rfl
def pin0 (i : Nat) : Bool := [true, true, false, true, true][i]?.getD false
theorem run_0 : Run 4 5 raw0 lit (Alarm true) pin0 1 2 ∧ 1≤1 ∧ 2≤2 ∧ (∀i u, Mix 4 5 raw0 true i u → i≤1 → u≤2 → 1≤i) := by
  exact checkRun 4 5 raw0 true 1 2 1 1 2 pin0 choice_0 rfl rfl rfl rfl rfl

def raw1 (i : Nat) : Nat := [0, 0, 1, 5, 5][i]?.getD 0
def freq1 (i : Nat) : Nat := [1, 0, 0, 0][i]?.getD 0
theorem file_1 : TallySheet 4 5 raw1 freq1 2 3 2 true := by
  exact checkSheet 4 5 raw1 freq1 2 3 2 true rfl rfl rfl rfl rfl
theorem least_1 : Lightest 4 5 raw1 0 ∧ Multiplicity 5 raw1 0=1 := by
  exact minimum 4 5 raw1 0 1 rfl rfl rfl rfl
theorem two_1 : Bounds 4 5 raw1 false 3 3 3 := by
  exact limits least_1 false 3 3 3 rfl rfl rfl
theorem seven_1 : Bounds 4 5 raw1 true 1 1 3 := by
  exact limits least_1 true 1 1 3 rfl rfl rfl
theorem all_1 : (Reach 4 5 raw1 lit two ↔ true=true) ∧ (Reach 4 5 raw1 lit Seven ↔ true=true) ∧ (EveryCode 4 5 raw1 lit ↔ true=true) := by
  exact complete file_1 two_1 seven_1 true true true rfl rfl rfl
theorem choice_1 : ChoiceClaim 4 5 raw1 false 3 0 3 3 true := by
  exact checkChoice two_1 3 0 3 3 true rfl rfl rfl
def pin1 (i : Nat) : Bool := [false, false, false, true, true][i]?.getD false
theorem run_1 : Run 4 5 raw1 lit (Alarm false) pin1 3 0 ∧ 3≤3 ∧ 0≤0 ∧ (∀i u, Mix 4 5 raw1 false i u → i≤3 → u≤0 → 3≤i) := by
  exact checkRun 4 5 raw1 false 3 0 3 3 0 pin1 choice_1 rfl rfl rfl rfl rfl

def raw2 (i : Nat) : Nat := [0, 0, 1, 1, 5][i]?.getD 0
def freq2 (i : Nat) : Nat := [2, 0, 0, 0][i]?.getD 0
theorem file_2 : TallySheet 4 5 raw2 freq2 2 3 2 true := by
  exact checkSheet 4 5 raw2 freq2 2 3 2 true rfl rfl rfl rfl rfl
theorem least_2 : Lightest 4 5 raw2 0 ∧ Multiplicity 5 raw2 0=2 := by
  exact minimum 4 5 raw2 0 2 rfl rfl rfl rfl
theorem two_2 : Bounds 4 5 raw2 false 4 3 3 := by
  exact limits least_2 false 4 3 3 rfl rfl rfl
theorem seven_2 : Bounds 4 5 raw2 true 2 1 3 := by
  exact limits least_2 true 2 1 3 rfl rfl rfl
theorem all_2 : (Reach 4 5 raw2 lit two ↔ false=true) ∧ (Reach 4 5 raw2 lit Seven ↔ false=true) ∧ (EveryCode 4 5 raw2 lit ↔ false=true) := by
  exact complete file_2 two_2 seven_2 false false false rfl rfl rfl
theorem choice_2 : ChoiceClaim 4 5 raw2 true 1 2 2 1 false := by
  exact checkChoice seven_2 1 2 2 1 false rfl rfl rfl

def raw3 (i : Nat) : Nat := [0, 0, 1, 1, 5][i]?.getD 0
def freq3 (i : Nat) : Nat := [2, 0, 0, 0][i]?.getD 0
theorem file_3 : TallySheet 4 5 raw3 freq3 2 3 2 true := by
  exact checkSheet 4 5 raw3 freq3 2 3 2 true rfl rfl rfl rfl rfl
theorem least_3 : Lightest 4 5 raw3 0 ∧ Multiplicity 5 raw3 0=2 := by
  exact minimum 4 5 raw3 0 2 rfl rfl rfl rfl
theorem two_3 : Bounds 4 5 raw3 false 4 3 3 := by
  exact limits least_3 false 4 3 3 rfl rfl rfl
theorem seven_3 : Bounds 4 5 raw3 true 2 1 3 := by
  exact limits least_3 true 2 1 3 rfl rfl rfl
theorem all_3 : (Reach 4 5 raw3 lit two ↔ false=true) ∧ (Reach 4 5 raw3 lit Seven ↔ false=true) ∧ (EveryCode 4 5 raw3 lit ↔ false=true) := by
  exact complete file_3 two_3 seven_3 false false false rfl rfl rfl
theorem choice_3 : ChoiceClaim 4 5 raw3 false 4 4 4 3 false := by
  exact checkChoice two_3 4 4 4 3 false rfl rfl rfl

def raw4 (i : Nat) : Nat := [0, 0, 0, 1, 7, 7][i]?.getD 0
def freq4 (i : Nat) : Nat := [1, 0, 0, 0, 0, 0][i]?.getD 0
theorem file_4 : TallySheet 6 6 raw4 freq4 3 5 2 true := by
  exact checkSheet 6 6 raw4 freq4 3 5 2 true rfl rfl rfl rfl rfl
theorem least_4 : Lightest 6 6 raw4 0 ∧ Multiplicity 6 raw4 0=1 := by
  exact minimum 6 6 raw4 0 1 rfl rfl rfl rfl
theorem two_4 : Bounds 6 6 raw4 false 4 5 5 := by
  exact limits least_4 false 4 5 5 rfl rfl rfl
theorem seven_4 : Bounds 6 6 raw4 true 1 2 5 := by
  exact limits least_4 true 1 2 5 rfl rfl rfl
theorem all_4 : (Reach 6 6 raw4 lit two ↔ true=true) ∧ (Reach 6 6 raw4 lit Seven ↔ true=true) ∧ (EveryCode 6 6 raw4 lit ↔ true=true) := by
  exact complete file_4 two_4 seven_4 true true true rfl rfl rfl
theorem choice_4 : ChoiceClaim 6 6 raw4 true 2 4 1 2 true := by
  exact checkChoice seven_4 2 4 1 2 true rfl rfl rfl
def pin4 (i : Nat) : Bool := [true, true, true, false, true, true][i]?.getD false
theorem run_4 : Run 6 6 raw4 lit (Alarm true) pin4 1 4 ∧ 1≤2 ∧ 4≤4 ∧ (∀i u, Mix 6 6 raw4 true i u → i≤2 → u≤4 → 1≤i) := by
  exact checkRun 6 6 raw4 true 2 4 1 2 4 pin4 choice_4 rfl rfl rfl rfl rfl

def raw5 (i : Nat) : Nat := [0, 0, 0, 1, 7, 7][i]?.getD 0
def freq5 (i : Nat) : Nat := [1, 0, 0, 0, 0, 0][i]?.getD 0
theorem file_5 : TallySheet 6 6 raw5 freq5 3 5 2 true := by
  exact checkSheet 6 6 raw5 freq5 3 5 2 true rfl rfl rfl rfl rfl
theorem least_5 : Lightest 6 6 raw5 0 ∧ Multiplicity 6 raw5 0=1 := by
  exact minimum 6 6 raw5 0 1 rfl rfl rfl rfl
theorem two_5 : Bounds 6 6 raw5 false 4 5 5 := by
  exact limits least_5 false 4 5 5 rfl rfl rfl
theorem seven_5 : Bounds 6 6 raw5 true 1 2 5 := by
  exact limits least_5 true 1 2 5 rfl rfl rfl
theorem all_5 : (Reach 6 6 raw5 lit two ↔ true=true) ∧ (Reach 6 6 raw5 lit Seven ↔ true=true) ∧ (EveryCode 6 6 raw5 lit ↔ true=true) := by
  exact complete file_5 two_5 seven_5 true true true rfl rfl rfl
theorem choice_5 : ChoiceClaim 6 6 raw5 true 2 3 2 2 true := by
  exact checkChoice seven_5 2 3 2 2 true rfl rfl rfl
def pin5 (i : Nat) : Bool := [false, true, true, false, true, true][i]?.getD false
theorem run_5 : Run 6 6 raw5 lit (Alarm true) pin5 2 3 ∧ 2≤2 ∧ 3≤3 ∧ (∀i u, Mix 6 6 raw5 true i u → i≤2 → u≤3 → 2≤i) := by
  exact checkRun 6 6 raw5 true 2 3 2 2 3 pin5 choice_5 rfl rfl rfl rfl rfl

def raw6 (i : Nat) : Nat := [0, 0, 0, 1, 7, 7][i]?.getD 0
def freq6 (i : Nat) : Nat := [1, 0, 0, 0, 0, 0][i]?.getD 0
theorem file_6 : TallySheet 6 6 raw6 freq6 3 5 2 true := by
  exact checkSheet 6 6 raw6 freq6 3 5 2 true rfl rfl rfl rfl rfl
theorem least_6 : Lightest 6 6 raw6 0 ∧ Multiplicity 6 raw6 0=1 := by
  exact minimum 6 6 raw6 0 1 rfl rfl rfl rfl
theorem two_6 : Bounds 6 6 raw6 false 4 5 5 := by
  exact limits least_6 false 4 5 5 rfl rfl rfl
theorem seven_6 : Bounds 6 6 raw6 true 1 2 5 := by
  exact limits least_6 true 1 2 5 rfl rfl rfl
theorem all_6 : (Reach 6 6 raw6 lit two ↔ true=true) ∧ (Reach 6 6 raw6 lit Seven ↔ true=true) ∧ (EveryCode 6 6 raw6 lit ↔ true=true) := by
  exact complete file_6 two_6 seven_6 true true true rfl rfl rfl
theorem choice_6 : ChoiceClaim 6 6 raw6 false 3 7 4 3 false := by
  exact checkChoice two_6 3 7 4 3 false rfl rfl rfl

def raw7 (i : Nat) : Nat := [0, 0, 1, 1, 6, 6][i]?.getD 0
def freq7 (i : Nat) : Nat := [2, 0, 0, 0, 0][i]?.getD 0
theorem file_7 : TallySheet 5 6 raw7 freq7 2 4 3 true := by
  exact checkSheet 5 6 raw7 freq7 2 4 3 true rfl rfl rfl rfl rfl
theorem least_7 : Lightest 5 6 raw7 0 ∧ Multiplicity 6 raw7 0=2 := by
  exact minimum 5 6 raw7 0 2 rfl rfl rfl rfl
theorem two_7 : Bounds 5 6 raw7 false 4 4 4 := by
  exact limits least_7 false 4 4 4 rfl rfl rfl
theorem seven_7 : Bounds 5 6 raw7 true 2 1 4 := by
  exact limits least_7 true 2 1 4 rfl rfl rfl
theorem all_7 : (Reach 5 6 raw7 lit two ↔ true=true) ∧ (Reach 5 6 raw7 lit Seven ↔ false=true) ∧ (EveryCode 5 6 raw7 lit ↔ false=true) := by
  exact complete file_7 two_7 seven_7 true false false rfl rfl rfl
theorem choice_7 : ChoiceClaim 5 6 raw7 false 4 0 4 4 true := by
  exact checkChoice two_7 4 0 4 4 true rfl rfl rfl
def pin7 (i : Nat) : Bool := [false, false, false, false, true, true][i]?.getD false
theorem run_7 : Run 5 6 raw7 lit (Alarm false) pin7 4 0 ∧ 4≤4 ∧ 0≤0 ∧ (∀i u, Mix 5 6 raw7 false i u → i≤4 → u≤0 → 4≤i) := by
  exact checkRun 5 6 raw7 false 4 0 4 4 0 pin7 choice_7 rfl rfl rfl rfl rfl

def raw8 (i : Nat) : Nat := [0, 0, 0, 1, 1, 6][i]?.getD 0
def freq8 (i : Nat) : Nat := [2, 0, 0, 0, 0][i]?.getD 0
theorem file_8 : TallySheet 5 6 raw8 freq8 3 4 2 true := by
  exact checkSheet 5 6 raw8 freq8 3 4 2 true rfl rfl rfl rfl rfl
theorem least_8 : Lightest 5 6 raw8 0 ∧ Multiplicity 6 raw8 0=2 := by
  exact minimum 5 6 raw8 0 2 rfl rfl rfl rfl
theorem two_8 : Bounds 5 6 raw8 false 5 4 4 := by
  exact limits least_8 false 5 4 4 rfl rfl rfl
theorem seven_8 : Bounds 5 6 raw8 true 2 2 4 := by
  exact limits least_8 true 2 2 4 rfl rfl rfl
theorem all_8 : (Reach 5 6 raw8 lit two ↔ false=true) ∧ (Reach 5 6 raw8 lit Seven ↔ true=true) ∧ (EveryCode 5 6 raw8 lit ↔ false=true) := by
  exact complete file_8 two_8 seven_8 false true false rfl rfl rfl
theorem choice_8 : ChoiceClaim 5 6 raw8 true 2 2 2 2 true := by
  exact checkChoice seven_8 2 2 2 2 true rfl rfl rfl
def pin8 (i : Nat) : Bool := [true, true, true, false, false, true][i]?.getD false
theorem run_8 : Run 5 6 raw8 lit (Alarm true) pin8 2 2 ∧ 2≤2 ∧ 2≤2 ∧ (∀i u, Mix 5 6 raw8 true i u → i≤2 → u≤2 → 2≤i) := by
  exact checkRun 5 6 raw8 true 2 2 2 2 2 pin8 choice_8 rfl rfl rfl rfl rfl

def raw9 (i : Nat) : Nat := [][i]?.getD 0
def freq9 (i : Nat) : Nat := [][i]?.getD 0
theorem file_9 : TallySheet 0 0 raw9 freq9 0 0 0 false := by
  exact checkSheet 0 0 raw9 freq9 0 0 0 false rfl rfl rfl rfl rfl
theorem two_9 : Bounds 0 0 raw9 false 1 0 0 := by
  exact noKind 0 0 raw9 false rfl
theorem seven_9 : Bounds 0 0 raw9 true 1 0 0 := by
  exact noKind 0 0 raw9 true rfl
theorem all_9 : (Reach 0 0 raw9 lit two ↔ false=true) ∧ (Reach 0 0 raw9 lit Seven ↔ false=true) ∧ (EveryCode 0 0 raw9 lit ↔ false=true) := by
  exact complete file_9 two_9 seven_9 false false false rfl rfl rfl
theorem choice_9 : ChoiceClaim 0 0 raw9 false 0 0 1 0 false := by
  exact checkChoice two_9 0 0 1 0 false rfl rfl rfl

def raw10 (i : Nat) : Nat := [0, 0, 4, 4][i]?.getD 0
def freq10 (i : Nat) : Nat := [0, 0, 0][i]?.getD 0
theorem file_10 : TallySheet 3 4 raw10 freq10 2 3 2 true := by
  exact checkSheet 3 4 raw10 freq10 2 3 2 true rfl rfl rfl rfl rfl
theorem two_10 : Bounds 3 4 raw10 false 1 0 3 := by
  exact noKind 3 4 raw10 false rfl
theorem seven_10 : Bounds 3 4 raw10 true 1 0 3 := by
  exact noKind 3 4 raw10 true rfl
theorem all_10 : (Reach 3 4 raw10 lit two ↔ false=true) ∧ (Reach 3 4 raw10 lit Seven ↔ false=true) ∧ (EveryCode 3 4 raw10 lit ↔ false=true) := by
  exact complete file_10 two_10 seven_10 false false false rfl rfl rfl
theorem choice_10 : ChoiceClaim 3 4 raw10 true 0 0 3 0 false := by
  exact checkChoice seven_10 0 0 3 0 false rfl rfl rfl

def raw11 (i : Nat) : Nat := [1, 2, 4][i]?.getD 0
def freq11 (i : Nat) : Nat := [1, 1, 0][i]?.getD 0
theorem file_11 : TallySheet 3 3 raw11 freq11 0 1 1 false := by
  exact checkSheet 3 3 raw11 freq11 0 1 1 false rfl rfl rfl rfl rfl
theorem least_11 : Lightest 3 3 raw11 0 ∧ Multiplicity 3 raw11 0=1 := by
  exact minimum 3 3 raw11 0 1 rfl rfl rfl rfl
theorem two_11 : Bounds 3 3 raw11 false 1 1 1 := by
  exact limits least_11 false 1 1 1 rfl rfl rfl
theorem seven_11 : Bounds 3 3 raw11 true 1 0 1 := by
  exact limits least_11 true 1 0 1 rfl rfl rfl
theorem all_11 : (Reach 3 3 raw11 lit two ↔ true=true) ∧ (Reach 3 3 raw11 lit Seven ↔ false=true) ∧ (EveryCode 3 3 raw11 lit ↔ false=true) := by
  exact complete file_11 two_11 seven_11 true false false rfl rfl rfl
theorem choice_11 : ChoiceClaim 3 3 raw11 false 2 1 1 1 true := by
  exact checkChoice two_11 2 1 1 1 true rfl rfl rfl
def pin11 (i : Nat) : Bool := [false, true, true][i]?.getD false
theorem run_11 : Run 3 3 raw11 lit (Alarm false) pin11 1 0 ∧ 1≤2 ∧ 0≤1 ∧ (∀i u, Mix 3 3 raw11 false i u → i≤2 → u≤1 → 1≤i) := by
  exact checkRun 3 3 raw11 false 2 1 1 1 0 pin11 choice_11 rfl rfl rfl rfl rfl

def raw12 (i : Nat) : Nat := [0, 0, 2, 1][i]?.getD 0
def freq12 (i : Nat) : Nat := [1, 1, 0][i]?.getD 0
theorem file_12 : TallySheet 3 4 raw12 freq12 2 1 0 false := by
  exact checkSheet 3 4 raw12 freq12 2 1 0 false rfl rfl rfl rfl rfl
theorem least_12 : Lightest 3 4 raw12 0 ∧ Multiplicity 4 raw12 0=1 := by
  exact minimum 3 4 raw12 0 1 rfl rfl rfl rfl
theorem two_12 : Bounds 3 4 raw12 false 3 1 1 := by
  exact limits least_12 false 3 1 1 rfl rfl rfl
theorem seven_12 : Bounds 3 4 raw12 true 1 1 1 := by
  exact limits least_12 true 1 1 1 rfl rfl rfl
theorem all_12 : (Reach 3 4 raw12 lit two ↔ false=true) ∧ (Reach 3 4 raw12 lit Seven ↔ true=true) ∧ (EveryCode 3 4 raw12 lit ↔ false=true) := by
  exact complete file_12 two_12 seven_12 false true false rfl rfl rfl
theorem choice_12 : ChoiceClaim 3 4 raw12 true 1 0 1 1 true := by
  exact checkChoice seven_12 1 0 1 1 true rfl rfl rfl
def pin12 (i : Nat) : Bool := [true, true, true, false][i]?.getD false
theorem run_12 : Run 3 4 raw12 lit (Alarm true) pin12 1 0 ∧ 1≤1 ∧ 0≤0 ∧ (∀i u, Mix 3 4 raw12 true i u → i≤1 → u≤0 → 1≤i) := by
  exact checkRun 3 4 raw12 true 1 0 1 1 0 pin12 choice_12 rfl rfl rfl rfl rfl

def raw13 (i : Nat) : Nat := [2, 3, 4, 5][i]?.getD 0
def freq13 (i : Nat) : Nat := [0, 1, 1, 1, 1, 0, 0][i]?.getD 0
theorem file_13 : TallySheet 7 4 raw13 freq13 0 3 0 false := by
  exact checkSheet 7 4 raw13 freq13 0 3 0 false rfl rfl rfl rfl rfl
theorem least_13 : Lightest 7 4 raw13 1 ∧ Multiplicity 4 raw13 1=1 := by
  exact minimum 7 4 raw13 1 1 rfl rfl rfl rfl
theorem two_13 : Bounds 7 4 raw13 false 1 3 3 := by
  exact limits least_13 false 1 3 3 rfl rfl rfl
theorem seven_13 : Bounds 7 4 raw13 true 1 0 3 := by
  exact limits least_13 true 1 0 3 rfl rfl rfl
theorem all_13 : (Reach 7 4 raw13 lit two ↔ true=true) ∧ (Reach 7 4 raw13 lit Seven ↔ false=true) ∧ (EveryCode 7 4 raw13 lit ↔ false=true) := by
  exact complete file_13 two_13 seven_13 true false false rfl rfl rfl
theorem choice_13 : ChoiceClaim 7 4 raw13 false 2 4 1 2 true := by
  exact checkChoice two_13 2 4 1 2 true rfl rfl rfl
def pin13 (i : Nat) : Bool := [false, true, true, true][i]?.getD false
theorem run_13 : Run 7 4 raw13 lit (Alarm false) pin13 1 2 ∧ 1≤2 ∧ 2≤4 ∧ (∀i u, Mix 7 4 raw13 false i u → i≤2 → u≤4 → 1≤i) := by
  exact checkRun 7 4 raw13 false 2 4 1 2 2 pin13 choice_13 rfl rfl rfl rfl rfl

def raw14 (i : Nat) : Nat := [0, 3, 3, 2, 8, 8][i]?.getD 0
def freq14 (i : Nat) : Nat := [0, 1, 2, 0, 0, 0, 0][i]?.getD 0
theorem file_14 : TallySheet 7 6 raw14 freq14 1 5 3 true := by
  exact checkSheet 7 6 raw14 freq14 1 5 3 true rfl rfl rfl rfl rfl
theorem least_14 : Lightest 7 6 raw14 1 ∧ Multiplicity 6 raw14 1=1 := by
  exact minimum 7 6 raw14 1 1 rfl rfl rfl rfl
theorem two_14 : Bounds 7 6 raw14 false 2 5 5 := by
  exact limits least_14 false 2 5 5 rfl rfl rfl
theorem seven_14 : Bounds 7 6 raw14 true 1 0 5 := by
  exact limits least_14 true 1 0 5 rfl rfl rfl
theorem all_14 : (Reach 7 6 raw14 lit two ↔ true=true) ∧ (Reach 7 6 raw14 lit Seven ↔ false=true) ∧ (EveryCode 7 6 raw14 lit ↔ false=true) := by
  exact complete file_14 two_14 seven_14 true false false rfl rfl rfl
theorem choice_14 : ChoiceClaim 7 6 raw14 false 2 4 2 2 true := by
  exact checkChoice two_14 2 4 2 2 true rfl rfl rfl
def pin14 (i : Nat) : Bool := [false, true, true, false, true, true][i]?.getD false
theorem run_14 : Run 7 6 raw14 lit (Alarm false) pin14 2 3 ∧ 2≤2 ∧ 3≤4 ∧ (∀i u, Mix 7 6 raw14 false i u → i≤2 → u≤4 → 2≤i) := by
  exact checkRun 7 6 raw14 false 2 4 2 2 3 pin14 choice_14 rfl rfl rfl rfl rfl
