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
