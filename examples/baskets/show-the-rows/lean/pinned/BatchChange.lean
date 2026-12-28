import EditPrice

/-! When do the effects of several checklist deletions first fail to add? -/
namespace BatchChange
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore EditPrice

def AllOn : Mark :=
fun _ => lit

def OneLine : Nat → Mark :=
fun i j => sameN j i

def Failed : Nat → Menu → Mark → Mark :=
fun m d u i => FitsInside m (d i) u

def PairIn : Nat → Mark → Nat → Nat → Prop :=
fun k t i j => both (ltN i k) (both (ltN j k) (both (neN i j)
    (both (eqB (t i) lit) (eqB (t j) lit))))

def HasPair : Nat → Mark → Prop :=
fun k t => someN (fun i => someN (fun j => PairIn k t i j))

def Twice : Nat → Mark → Bool :=
fun k t => anyIndex k (fun i => andB (t i)
  (anyIndex k (fun j => andB (notB (sameN i j)) (t j))))

def Passed : Nat → Nat → Menu → Mark → Mark → Prop :=
fun k m d t u => EveryQuote.Sub k (Failed m d u) t

def Opened : Nat → Mark → Mark → Bool :=
fun k t f => andB (FitsInside k f t) (anyIndex k f)

def Beyond : Nat → Mark → Mark → Bool :=
fun k t f => andB (FitsInside k f t) (Twice k f)

def Interaction : Nat → Nat → Menu → Mark → Prop :=
fun k m d t => someRead (fun u => both (Passed k m d t u) (HasPair k (Failed m d u)))

def Joins : Menu → Nat → Nat → Mark :=
fun d i j x => orB (d i x) (d j x)

def Together : Nat → Menu → Mark → Mark :=
fun k d t x => anyIndex k (fun i => andB (t i) (d i x))

def PairTest : Nat → Nat → Menu → Mark → Prop :=
fun k m d t => someN (fun i => someN (fun j => both (PairIn k t i j)
    (Passed k m d t (Joins d i j))))

def Proper : Nat → Mark → Mark → Prop :=
fun k a t => both (EveryQuote.Sub k a t) (deny (EveryQuote.Sub k t a))

def First : Nat → Nat → Menu → Mark → Prop :=
fun k m d t => both (Interaction k m d t)
   (eachMark (fun a => implies (Proper k a t) (deny (Interaction k m d a))))

def Forces : Nat → Nat → Menu → Mark → Prop :=
fun k m d t => allN (fun i => allN (fun j => implies (PairIn k t i j)
    (EveryQuote.Sub m (Together k d t) (Joins d i j))))

def Pattern : Nat → Nat → Menu → Mark → Prop :=
fun k m d t => both (HasPair k t)
   (both (Passed k m d t (Together k d t)) (Forces k m d t))

def Gain : Nat → Nat → Menu → Mark → Pay :=
fun k m d t e => PayIf (Opened k t (Failed m d (Opposite e)))

def Excess : Nat → Nat → Menu → Mark → Pay :=
fun k m d t e => PayIf (Beyond k t (Failed m d (Opposite e)))

def Batch : Nat → Nat → Menu → Mark → Nat :=
fun k m d t => Tally m (Gain k m d t)

def SeparateCost : Nat → Nat → Menu → Mark → Nat :=
fun k m d t => sumN k (fun i => choose (t i) (Batch k m d (OneLine i)) zero)

def ExtraCost : Nat → Nat → Menu → Mark → Nat :=
fun k m d t => Tally m (Excess k m d t)

def Additive : Nat → Nat → Menu → Mark → Prop :=
fun k m d t => eqN (Batch k m d t) (SeparateCost k m d t)

def Irredundant : Nat → Nat → Menu → Prop :=
fun k m d => allN (fun i => allN (fun j => implies (ltN i k) (implies (ltN j k)
   (implies (EveryQuote.Sub m (d i) (d j)) (eqN i j)))))

def AllExcept : Menu :=
fun i j => notB (sameN i j)

def Possible : Nat → Nat → Prop :=
fun k m => someMenu (fun d => both (Irredundant k m d) (First k m d AllOn))

def Closure : Nat → Nat → Menu → Nat → Nat → Mark :=
fun k m d i j x => andB (lower x k) (Failed m d (Joins d i j) x)

def Candidate : Nat → Nat → Menu → Mark → Prop :=
fun k m d t => someN (fun i => someN (fun j => both (PairIn k AllOn i j)
   (EqualOn k (Closure k m d i j) t)))

def FailLaw : Prop :=
allN (fun m => allMenu (fun d => eachMark (fun u => allN (fun i =>
  iffP (eqB (Failed m d u i) lit) (EveryQuote.Sub m (d i) u)))))

def PairLaw : Prop :=
allN (fun k => eachMark (fun t =>
  iffP (eqB (Twice k t) lit) (HasPair k t)))

def GainLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t => eachMark (fun u =>
  iffP (eqB (Opened k t (Failed m d u)) lit)
    (both (Passed k m d t u) (deny (Passed k m d (fun _ => off) u))))))))

def MissedLaw : Prop :=
allN (fun k => eachMark (fun t => eachMark (fun f =>
  iffP (eqB (Beyond k t f) lit)
    (both (eqB (Opened k t f) lit)
     (allN (fun i => implies (ltN i k) (eqB (Opened k (OneLine i) f) off)))))))

def PairTestLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (Interaction k m d t) (PairTest k m d t)))))

def AllFailLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t => eachMark (fun u =>
  implies (First k m d t) (implies (Passed k m d t u)
    (implies (HasPair k (Failed m d u)) (EqualOn k (Failed m d u) t))))))))

def FirstLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (First k m d t) (Pattern k m d t)))))

def SheetLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t => eachMark (fun u =>
  implies (First k m d t)
    (iffP (eqB (Beyond k t (Failed m d u)) lit)
      (both (Passed k m d t u) (EveryQuote.Sub m (Together k d t) u))))))))

def LedgerLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  eqN (Batch k m d t) (addN (SeparateCost k m d t) (ExtraCost k m d t))))))

def WeightLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  both (eqN (Batch k m d t) (Weighted m (Gain k m d t)))
    (eqN (ExtraCost k m d t) (Weighted m (Excess k m d t)))))))

def StrictLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (ltN (SeparateCost k m d t) (Batch k m d t)) (Interaction k m d t)))))

def AddLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (Additive k m d t) (deny (PairTest k m d t))))))

def BatchLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (First k m d t)
    (both (ltN (SeparateCost k m d t) (Batch k m d t))
     (eachMark (fun a => implies (Proper k a t) (Additive k m d a))))))))

def SharpLaw : Prop :=
allN (fun k => allN (fun m =>
  implies (leN two k) (implies (leN k m)
    (both (Irredundant k m AllExcept) (First k m AllExcept AllOn)))))

def LimitLaw : Prop :=
allN (fun k => allN (fun m =>
  iffP (Possible k m) (both (leN two k) (leN k m))))

def TriangleLaw : Prop :=
both (eqN (SeparateCost three three AllExcept AllOn) six)
    (both (eqN (ExtraCost three three AllExcept AllOn) six)
      (eqN (Batch three three AllExcept AllOn) (addN six six)))

def SeventeenLaw : Prop :=
both (Possible seventeen seventeen) (deny (Possible seventeen (minus seventeen one)))

def FloorLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t => eachMark (fun u =>
  implies (eqB (Beyond k t (Failed m d u)) lit)
    (leN (Weight m (Opposite u)) (ExtraCost k m d t)))))))

def CrownLaw : Prop :=
allN (fun k => allN (fun m =>
  implies (leN two k) (eqN (ExtraCost k m AllExcept AllOn) (Fact m))))

def ReachLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (Interaction k m d t)
    (someRead (fun a => both (Candidate k m d a) (EveryQuote.Sub k a t)))))))

def MinimalLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun t =>
  iffP (First k m d t)
    (both (Candidate k m d t)
      (eachMark (fun a => implies (Proper k a t) (deny (Candidate k m d a)))))))))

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

theorem fail_law : FailLaw := by
  exact fun m d u i => SameScore.inside_law m (d i) u

theorem pair_law : PairLaw := by
  intro k t
  unfold Twice
  change anyIndex k _ = true ↔ _
  rw [any_ok]
  constructor
  · rintro ⟨i,l,h⟩
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨j,g,z⟩ := (any_ok k _).mp b
    obtain ⟨q,v⟩ := (Bool.and_eq_true _ _).mp z
    exact ⟨i,j,l,g,fun e => by change i=j at e; simp [notB,sameN,e] at q,a,v⟩
  · rintro ⟨i,j,l,g,h,a,b⟩
    refine ⟨i,l,(Bool.and_eq_true _ _).mpr ⟨a,(any_ok k _).mpr ⟨j,g,?_⟩⟩⟩
    change i≠j at h
    exact (Bool.and_eq_true _ _).mpr ⟨by simp [notB,sameN,h],b⟩

private theorem on {k t f} :
    Opened k t f=true ↔ EveryQuote.Sub k f t ∧ ∃ i,i<k ∧ f i=true := by
  unfold Opened andB
  rw [Bool.and_eq_true,any_ok]
  exact and_congr_left (fun _ => inside_law _ _ _)

private theorem extra {k t f} :
    Beyond k t f=true ↔ EveryQuote.Sub k f t ∧ HasPair k f := by
  unfold Beyond andB
  rw [Bool.and_eq_true]
  exact and_congr (inside_law _ _ _) (pair_law _ _)

theorem gain_law : GainLaw := by
  intro k m d t u
  constructor
  · intro e
    obtain ⟨p,i,l,z⟩ := on.mp e
    exact ⟨p,fun h => Bool.noConfusion (h i l z : false=true)⟩
  · rintro ⟨p,n⟩
    apply on.mpr
    refine ⟨p,?_⟩
    by_cases y : ∃ i,i<k ∧ Failed m d u i=true
    · exact y
    · exact False.elim (n (fun i l z => False.elim (y ⟨i,l,z⟩)))

private theorem one_yes {i j : Nat} : OneLine i j=true ↔ j=i := by
  simp [OneLine,sameN]

private theorem lone {k f i} (l : i<k) (z : f i=true) (q : ¬HasPair k f) :
    Opened k (OneLine i) f=true := by
  refine on.mpr ⟨?_,i,l,z⟩
  intro j h p
  apply one_yes.mpr
  by_cases e : j=i
  · exact e
  · exact False.elim (q ⟨j,i,h,l,e,p,z⟩)

theorem missed_law : MissedLaw := by
  intro k t f
  constructor
  · intro e
    obtain ⟨p,i,j,l,g,h,a,b⟩ := extra.mp e
    refine ⟨on.mpr ⟨p,i,l,a⟩,?_⟩
    intro x _
    change Opened k (OneLine x) f=false
    cases v : Opened k (OneLine x) f with
    | false => rfl
    | true =>
      have s := (on.mp v).1
      exact False.elim (h ((one_yes.mp (s i l a)).trans (one_yes.mp (s j g b)).symm))
  · rintro ⟨e,no⟩
    obtain ⟨p,i,l,z⟩ := on.mp e
    apply extra.mpr
    refine ⟨p,?_⟩
    by_cases q : HasPair k f
    · exact q
    · exact Bool.noConfusion ((lone l z q).symm.trans (no i l))

private theorem lift_pair {k f t i j} (s : EveryQuote.Sub k f t) (p : PairIn k f i j) :
    PairIn k t i j := by
  obtain ⟨l,g,h,a,b⟩ := p
  exact ⟨l,g,h,s i l a,s j g b⟩

private theorem prefix_pass {k m d t u v} (s : EveryQuote.Sub m v u) (p : Passed k m d t u) :
    Passed k m d t v := by
  intro i l z
  exact p i l ((fail_law _ _ _ _).mpr (fun x h a => s x h ((fail_law _ _ _ _).mp z x h a)))

private theorem join_le {k m d u i j} (p : PairIn k (Failed m d u) i j) :
    EveryQuote.Sub m (Joins d i j) u := by
  intro x h y
  rcases (Bool.or_eq_true _ _).mp y with a|b
  · exact (fail_law _ _ _ _).mp p.2.2.2.1 x h a
  · exact (fail_law _ _ _ _).mp p.2.2.2.2 x h b

private theorem join_fails {k m d i j t} (p : PairIn k t i j) :
    PairIn k (Failed m d (Joins d i j)) i j := by
  refine ⟨p.1,p.2.1,p.2.2.1,(fail_law _ _ _ _).mpr ?_,(fail_law _ _ _ _).mpr ?_⟩
  · exact fun _ _ y => (Bool.or_eq_true _ _).mpr (Or.inl y)
  · exact fun _ _ y => (Bool.or_eq_true _ _).mpr (Or.inr y)

theorem pair_test_law : PairTestLaw := by
  intro k m d t
  constructor
  · rintro ⟨u,p,i,j,h⟩
    exact ⟨i,j,lift_pair p h,prefix_pass (join_le h) p⟩
  · rintro ⟨i,j,h,p⟩
    exact ⟨_,p,i,j,join_fails h⟩

theorem all_fail_law : AllFailLaw := by
  intro k m d t u first p pair
  have back : EveryQuote.Sub k t (Failed m d u) := by
    cases e : FitsInside k t (Failed m d u) with
    | true => exact (inside_law _ _ _).mp e
    | false =>
      have no : ¬EveryQuote.Sub k t (Failed m d u) :=
        fun b => Bool.noConfusion (e.symm.trans ((inside_law _ _ _).mpr b))
      exact False.elim (first.2 _ ⟨p,no⟩ ⟨u,fun _ _ v => v,pair⟩)
  intro i l
  have a : Failed m d u i=true ↔ t i=true := ⟨p i l,back i l⟩
  exact Bool.eq_iff_iff.mpr a

private theorem together_iff {k d t x} :
    Together k d t x=true ↔ ∃ i,i<k ∧ t i=true ∧ d i x=true := by
  unfold Together andB
  rw [any_ok]
  simp only [Bool.and_eq_true]

private theorem merge_fails {k d t m u} :
    EveryQuote.Sub m (Together k d t) u ↔ EveryQuote.Sub k t (Failed m d u) := by
  constructor
  · intro h i l z
    exact (fail_law _ _ _ _).mpr (fun x g e => h x g (together_iff.mpr ⟨i,l,z,e⟩))
  · intro h x g e
    obtain ⟨i,l,z,v⟩ := together_iff.mp e
    exact (fail_law _ _ _ _).mp (h i l z) x g v

private theorem join_small {k d t i j m} (p : PairIn k t i j) :
    EveryQuote.Sub m (Joins d i j) (Together k d t) := by
  intro x _ z
  rcases (Bool.or_eq_true _ _).mp z with a|a
  · exact together_iff.mpr ⟨i,p.1,p.2.2.2.1,a⟩
  · exact together_iff.mpr ⟨j,p.2.1,p.2.2.2.2,a⟩

private theorem all_back {k m d t u} (h : First k m d t)
    (p : Passed k m d t u) (f : HasPair k (Failed m d u)) :
    EveryQuote.Sub k t (Failed m d u) :=
  fun i l v => Eq.trans (all_fail_law k m d t u h p f i l) v

theorem first_law : FirstLaw := by
  intro k m d t
  constructor
  · intro h
    obtain ⟨u,p,f⟩ := h.1
    have base := prefix_pass (merge_fails.mpr (all_back h p f)) p
    refine ⟨?_,base,?_⟩
    · obtain ⟨i,j,a⟩ := f
      exact ⟨i,j,lift_pair p a⟩
    · intro i j pair
      exact merge_fails.mpr (all_back h (prefix_pass (join_small pair) base) ⟨i,j,join_fails pair⟩)
  · rintro ⟨⟨i,j,pair⟩,base,forces⟩
    refine ⟨(pair_test_law _ _ _ _).mpr ⟨i,j,pair,prefix_pass (join_small pair) base⟩,?_⟩
    rintro a ⟨sub,less⟩ ⟨u,p,b,c,h⟩
    have z := forces b c (lift_pair sub (lift_pair p h))
    have big := join_le h
    have all : EveryQuote.Sub m (Together k d t) u := fun x g y => big x g (z x g y)
    exact less (fun r l v => p r l (merge_fails.mp all r l v))

theorem sheet_law : SheetLaw := by
  intro k m d t u h
  constructor
  · intro yes
    obtain ⟨p,f⟩ := extra.mp yes
    exact ⟨p,merge_fails.mpr (all_back h p f)⟩
  · rintro ⟨p,v⟩
    obtain ⟨i,j,q⟩ := ((first_law _ _ _ _).mp h).1
    exact extra.mpr ⟨p,i,j,lift_pair (merge_fails.mp v) q⟩

private theorem total_zero {k : Nat} {f : View} (h : ∀i,i<k → f i=0) : sumN k f=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sumN,ih (fun i l => h i (by omega)),h k (by omega)]

private theorem total_one {k i : Nat} {f : View} (l : i<k) (v : f i=1)
    (h : ∀j,j<k → j≠i → f j=0) : sumN k f=1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sumN]
    by_cases e : k=i
    · subst i
      rw [total_zero (f:=f) (k:=k) (fun j g => h j (by omega) (by omega)),v]
    · rw [ih (by omega) (fun j g => h j (by omega)),h k (by omega) e]

private theorem unit_at (k : Nat) (t f : Mark) :
    PayIf (Opened k t f)=
     sumN k (fun i => choose (t i) (PayIf (Opened k (OneLine i) f)) zero) + PayIf (Beyond k t f) := by
  cases a : Opened k t f with
  | false =>
    have n : Beyond k t f=false := by
      cases b : Beyond k t f with
      | false => rfl
      | true => exact Bool.noConfusion (a.symm.trans (((missed_law k t f).mp b).1))
    rw [n,total_zero]
    · rfl
    intro i l
    cases z : t i with
    | false => rfl
    | true =>
      cases e : Opened k (OneLine i) f with
      | false => rfl
      | true =>
        obtain ⟨p,h⟩ := on.mp e
        have bad : Opened k t f=true := by
          apply on.mpr
          refine ⟨?_,h⟩
          intro j g y;have eq := one_yes.mp (p j g y);subst j;exact z
        exact Bool.noConfusion (a.symm.trans bad)
  | true =>
    obtain ⟨p,i,l,h⟩ := on.mp a
    cases b : Beyond k t f with
    | true =>
      rw [total_zero]
      · rfl
      intro j g
      have e : Opened k (OneLine j) f=false := ((missed_law k t f).mp b).2 j g
      rw [e];cases t j <;> rfl
    | false =>
      have q : ¬HasPair k f := fun y => Bool.noConfusion (b.symm.trans (extra.mpr ⟨p,y⟩))
      rw [total_one l]
      · rfl
      · have yes : t i=true := p i l h
        rw [yes,lone l h q];rfl
      · intro j g ne
        cases e : Opened k (OneLine j) f with
        | false => cases t j <;> rfl
        | true => exact False.elim (ne (one_yes.mp ((on.mp e).1 i l h)).symm)

private theorem sum_eq {n} {f g : View} (h : ∀i,f i=g i) : sumN n f=sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN,sumN,ih,h]

private theorem sum_add (n : Nat) (f g : View) :
    sumN n (fun i => f i+g i)=sumN n f+sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumN,ih];omega

private theorem swap (n k : Nat) (f : Nat → View) :
    sumN n (fun z => sumN k (f z))=sumN k (fun i => sumN n (fun z => f z i)) := by
  induction k with
  | zero => exact total_zero (fun _ _ => rfl)
  | succ k ih =>
    simp only [sumN]
    rw [sum_add,ih]

theorem ledger_law : LedgerLaw := by
  intro k m d t
  let r := fun z => Failed m d (Opposite (Early (Schedule m z)))
  let f := fun z i => choose (t i) (PayIf (Opened k (OneLine i) (r z))) zero
  let n := Fact (m+1)
  change sumN n (fun z => PayIf (Opened k t (r z))) =
    sumN k (fun i => choose (t i) (sumN n (fun z => PayIf (Opened k (OneLine i) (r z)))) zero)
     + sumN n (fun z => PayIf (Beyond k t (r z)))
  rw [sum_eq (n:=n) (fun z => unit_at k t (r z)),sum_add,swap n k f]
  apply congrArg (fun x => x+_)
  apply sum_eq
  intro i
  unfold f
  cases t i with
  | false => exact total_zero (fun _ _ => rfl)
  | true => rfl

private theorem failed_same {m d u v} (h : EqualOn m u v) :
    Failed m d u=Failed m d v := by
  funext i
  apply Bool.eq_iff_iff.mpr
  have z : Failed m d u i=true ↔ EveryQuote.Sub m (d i) u := fail_law _ _ _ _
  have y : Failed m d v i=true ↔ EveryQuote.Sub m (d i) v := fail_law _ _ _ _
  rw [z,y]
  exact ⟨fun sub j l a => Eq.trans (Eq.symm (h j l)) (sub j l a),
    fun sub j l a => Eq.trans (h j l) (sub j l a)⟩

private theorem local_excess (k m d t) : Scope m (Excess k m d t) := by
  intro s u e
  unfold eqN Excess
  rw [failed_same (m:=m) (d:=d) (u:=Opposite s) (v:=Opposite u)
    (fun i l => congrArg notB (e i l))]

theorem weight_law : WeightLaw := by
  intro k m d t
  refine ⟨SameScore.weight_law _ _ ?_,SameScore.weight_law _ _ (local_excess _ _ _ _)⟩
  intro s u e
  unfold eqN Gain
  rw [failed_same (m:=m) (d:=d) (u:=Opposite s) (v:=Opposite u)
    (fun i l => congrArg notB (e i l))]

private theorem expense (k m d t) :
    Scope m (fun s => Weight m s * Excess k m d t s) := by
  intro s u e
  have h : ∀n,n≤m → size n s=size n u := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro l
      have eq : s n=u n := e n l
      rw [size,size,eq,ih (by omega)]
  have a : Excess k m d t s=Excess k m d t u := local_excess k m d t s u e
  simp only [eqN,Weight]
  rw [a,h m (Nat.le_refl _)]

private theorem involute (s : Mark) : Opposite (Opposite s)=s := by
  funext j;simp [Opposite,notB]

theorem floor_law : FloorLaw := by
  intro k m d t u h
  have z := (EditPrice.point_law m _ (Opposite u) (expense k m d t)).1
  have cost : ExtraCost k m d t=Weighted m (Excess k m d t) := (weight_law k m d t).2
  have p : Excess k m d t (Opposite u)=1 := by
    change Beyond k t (Failed m d u)=true at h
    unfold Excess;rw [involute,h];rfl
  unfold leN at z ⊢
  rw [cost]
  rw [p,Nat.mul_one] at z
  exact z

private theorem sum_has {n : Nat} {f : View} (pos : 0<sumN n f) :
    ∃i,i<n ∧ 0<f i := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl _ pos)
  | succ n ih =>
    rw [sumN] at pos
    by_cases e : 0<f n
    · exact ⟨n,by omega,e⟩
    · obtain ⟨i,l,z⟩ := ih (by omega)
      exact ⟨i,by omega,z⟩

theorem strict_law : StrictLaw := by
  intro k m d t
  have e : Batch k m d t=SeparateCost k m d t+ExtraCost k m d t := ledger_law k m d t
  change SeparateCost k m d t < Batch k m d t ↔ _
  rw [e]
  constructor
  · intro pos
    have good : 0<ExtraCost k m d t := by omega
    unfold ExtraCost Tally at good
    obtain ⟨z,_,h⟩ := sum_has good
    let u := Opposite (Early (Schedule m z))
    change 0<PayIf (Beyond k t (Failed m d u)) at h
    cases a : Beyond k t (Failed m d u) with
    | false => rw [a] at h;exact False.elim (Nat.lt_irrefl _ h)
    | true => exact ⟨u,extra.mp a⟩
  · rintro ⟨u,p,f⟩
    have lo : Weight m (Opposite u) ≤ ExtraCost k m d t := floor_law _ _ _ _ _ (extra.mpr ⟨p,f⟩)
    have hi : 0<Weight m (Opposite u) :=
      Nat.mul_pos (OmissionClock.positive_law _ _ _) (OmissionClock.positive_law _ _ _)
    omega

theorem add_law : AddLaw := by
  intro k m d t
  have a : SeparateCost k m d t < Batch k m d t ↔ PairTest k m d t :=
    Iff.trans (strict_law _ _ _ _) (pair_test_law _ _ _ _)
  have e : Batch k m d t=SeparateCost k m d t+ExtraCost k m d t := ledger_law k m d t
  change Batch k m d t=SeparateCost k m d t ↔ ¬PairTest k m d t
  rw [← a];omega

theorem batch_law : BatchLaw := by
  intro k m d t
  constructor
  · rintro ⟨h,no⟩
    exact ⟨(strict_law _ _ _ _).mpr h,fun a g => (add_law _ _ _ _).mpr
       (fun p => no a g ((pair_test_law _ _ _ _).mpr p))⟩
  · rintro ⟨h,ok⟩
    exact ⟨(strict_law _ _ _ _).mp h,fun a g p =>
       (add_law _ _ _ _).mp (ok a g) ((pair_test_law _ _ _ _).mp p)⟩

private theorem joined_all {i j : Nat} (e : i≠j) (x : Nat) : Joins AllExcept i j x=true := by
  by_cases a : i=x
  · subst x
    simp [Joins,orB,AllExcept,sameN,notB,Ne.symm e]
  · simp [Joins,orB,AllExcept,sameN,notB,a]

private theorem extreme {k m : Nat} (twoK : 2≤k) : First k m AllExcept AllOn := by
  apply (first_law _ _ _ _).mpr
  exact ⟨⟨0,1,by change 0<k;omega,by change 1<k;omega,by change (0:Nat)≠1;decide,rfl,rfl⟩,
    (fun _ _ _ => rfl),fun _ _ p x _ _ => joined_all p.2.2.1 x⟩

theorem sharp_law : SharpLaw := by
  intro k m twoK km
  refine ⟨?_,extreme twoK⟩
  intro i j l g sub
  change i=j
  by_cases e : i=j
  · exact e
  · have bad : AllExcept j j=true := sub j (Nat.lt_of_lt_of_le g km)
      (by change AllExcept i j=true; simp [AllExcept,notB,sameN,e])
    simp [AllExcept,notB,sameN] at bad

private theorem hole {k m d} (twoK : 2≤k) (h : Irredundant k m d) (i : Nat) (l : i<k) :
    ∃x,x<m ∧ Together k d AllOn x=true ∧ d i x=false := by
  have other : ∃j,j<k ∧ j≠i := by
    by_cases e : i=0
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,by omega⟩
  obtain ⟨j,g,ne⟩ := other
  have missing : anyIndex m (fun x => andB (d j x) (notB (d i x)))=true := by
    cases a : anyIndex m (fun x => andB (d j x) (notB (d i x))) with
    | true => rfl
    | false =>
      have fits : FitsInside m (d j) (d i)=true := by unfold FitsInside;rw [a];rfl
      exact False.elim (ne (h j i g l ((inside_law _ _ _).mp fits)))
  obtain ⟨x,b,c⟩ := (any_ok _ _).mp missing
  obtain ⟨on,off⟩ := (Bool.and_eq_true _ _).mp c
  exact ⟨x,b,together_iff.mpr ⟨j,g,rfl,on⟩,by simpa [notB] using off⟩

theorem limit_law : LimitLaw := by
  intro k m
  constructor
  · rintro ⟨d,irr,h⟩
    obtain ⟨⟨p,q,l,g,e,_,_⟩,_,force⟩ := (first_law _ _ _ _).mp h
    have a : 2≤k := by change p<k at l;change q<k at g;change p≠q at e;omega
    let w (i : Nat) := if v : i<k then Classical.choose (hole a irr i v) else 0
    have hw (i : Nat) (v : i<k) : w i<m ∧ Together k d AllOn (w i)=true ∧ d i (w i)=false := by
      unfold w;rw [dite_eq_left v];exact Classical.choose_spec (hole a irr i v)
    refine ⟨a,(RunNames.capacity_law k m).mp ⟨w,fun i v => (hw i v).1,
      (RunNames.label_law _ _).mpr ?_⟩⟩
    intro i j u v same
    by_cases y : i=j
    · exact y
    · have z : Joins d i j (w i)=true :=
        force i j ⟨u,v,y,rfl,rfl⟩ _ (hw i u).1 (hw i u).2.1
      change w i=w j at same
      unfold Joins at z
      rw [(hw i u).2.2,same,(hw j v).2.2] at z
      contradiction
  · rintro ⟨a,b⟩
    exact ⟨AllExcept,sharp_law _ _ a b⟩

theorem triangle_law : TriangleLaw := by
  unfold TriangleLaw both eqN
  decide +kernel

theorem seventeen_law : SeventeenLaw := by
  exact ⟨(limit_law _ _).mpr ⟨by unfold leN;decide,by unfold leN;decide⟩,
    fun p => (show ¬(17≤16) by decide) (((limit_law _ _).mp p).2)⟩

theorem crown_law : CrownLaw := by
  intro k m twoK
  have a : 2≤k := twoK
  have full : Beyond k AllOn (Failed m AllExcept AllOn)=true := by
    apply extra.mpr
    have z : ∀i,Failed m AllExcept AllOn i=true :=
      fun i => (fail_law _ _ _ _).mpr (fun _ _ _ => rfl)
    exact ⟨fun _ _ _ => rfl,0,1,by change 0<k;omega,by change 1<k;omega,by change (0:Nat)≠1;decide,z _,z _⟩
  let e := Opposite AllOn
  have witness : Excess k m AllExcept AllOn e=1 := by
    unfold e Excess;rw [involute,full];rfl
  have mass : Weight m e=Fact m := by
    have z : size m e=0 := by
      clear witness full
      induction m with
      | zero => rfl
      | succ m ih => rw [size,ih];rfl
    unfold Weight times minus
    rw [z,Nat.sub_zero];exact Nat.one_mul _
  have single := (EditPrice.point_law m _ e (expense k m AllExcept AllOn)).2
  have value : ExtraCost k m AllExcept AllOn=Weighted m (Excess k m AllExcept AllOn) :=
    (weight_law _ _ _ _).2
  change ExtraCost k m AllExcept AllOn=Fact m
  rw [value,← mass,← Nat.mul_one (Weight m e),← witness]
  apply single.mpr
  intro s pos x b
  have y : Beyond k AllOn (Failed m AllExcept (Opposite s))=true := by
    cases c : Beyond k AllOn (Failed m AllExcept (Opposite s)) with
    | true => rfl
    | false =>
      change 0<Weight m s * Excess k m AllExcept AllOn s at pos
      unfold Excess at pos;rw [c] at pos
      change 0<Weight m s * 0 at pos;omega
  obtain ⟨_,i,j,p⟩ := extra.mp y
  have g : (!s x)=true := join_le p x b (joined_all p.2.2.1 x)
  change s x=false
  simpa using g

private theorem bound_bit {k m d i j x} (h : x<k) :
    Closure k m d i j x=Failed m d (Joins d i j) x := by
  simp [Closure,lower,h,andB]

theorem reach_law : ReachLaw := by
  intro k m d t
  constructor
  · intro e
    obtain ⟨i,j,y,p⟩ := (pair_test_law _ _ _ _).mp e
    refine ⟨Closure k m d i j,⟨i,j,⟨y.1,y.2.1,y.2.2.1,rfl,rfl⟩,fun _ _ => rfl⟩,?_⟩
    exact fun x h a => p x h (Eq.trans (bound_bit h).symm a)
  · rintro ⟨a,⟨i,j,pair,eq⟩,sub⟩
    refine ⟨Joins d i j,?_,i,j,join_fails pair⟩
    intro x h y
    exact sub x h (Eq.trans (Eq.symm (eq x h)) ((bound_bit h).trans y))

theorem minimal_law : MinimalLaw := by
  intro k m d t
  constructor
  · rintro ⟨e,no⟩
    obtain ⟨a,c,s⟩ := (reach_law _ _ _ _).mp e
    have back : EveryQuote.Sub k t a := by
      cases v : FitsInside k t a with
      | true => exact (inside_law _ _ _).mp v
      | false =>
        have n : ¬EveryQuote.Sub k t a :=
          fun f => Bool.noConfusion (v.symm.trans ((inside_law _ _ _).mpr f))
        exact False.elim (no a ⟨s,n⟩ ((reach_law _ _ _ _).mpr ⟨a,c,fun _ _ b => b⟩))
    refine ⟨?_,fun b small z => no b small ((reach_law _ _ _ _).mpr ⟨b,z,fun _ _ w => w⟩)⟩
    obtain ⟨i,j,p,v⟩ := c
    refine ⟨i,j,p,fun x h => Eq.trans (v x h) ?_⟩
    exact Bool.eq_iff_iff.mpr ⟨s x h,back x h⟩
  · rintro ⟨z,no⟩
    refine ⟨(reach_law _ _ _ _).mpr ⟨t,z,fun _ _ y => y⟩,?_⟩
    intro a h y
    obtain ⟨b,u,sub⟩ := (reach_law _ _ _ _).mp y
    exact no b ⟨fun x l p => h.1 x l (sub x l p),
      fun v => h.2 (fun x l p => sub x l (v x l p))⟩ u

end BatchChange
