import MissingFactors

/-! Exact counts of compatible full review orders with only the final list given. -/
namespace ForgottenOrder
open RunNames LineItems EveryQuote DecisionTime OmissionClock MissingFactors

def sumTo : Nat → View → Nat
  | 0, _ => 0
  | n+1, g => sumTo n g + g n

def countFold (op : Nat → (Mark → Nat) → Mark → Nat) : Nat → Mark → Nat
  | 0, _ => 1
  | n+1, s => op n (countFold op n) s

def pathFold (op : (Mark → View → Prop) → Mark → View → Prop) : Nat → Mark → View → Prop
  | 0, _, _ => True
  | n+1, s, w => op (pathFold op n) s w

def rankFold (op : Nat → (Mark → View → Nat) → Mark → View → Nat) : Nat → Mark → View → Nat
  | 0, _, _ => 0
  | n+1, s, w => op n (rankFold op n) s w

abbrev Rule := Mark → Mark
def allRule (p : Rule → Prop) := ∀ g,p g

def Fresh : Mark :=
fun _ => lit

def Take : Mark → Nat → Mark :=
fun s i j => andB (s j) (notB (sameN i j))

def Tail : View → View :=
fun w i => w (successor i)

def Branch : Rule → (Mark → Nat) → Mark → View :=
fun g cost s i => choose (g s i) (cost (Take s i)) zero

def Tree : Nat → Rule → Nat → Mark → Nat :=
fun m g => countFold (fun _ cost s => sumTo m (Branch g cost s))

def Path : Nat → Rule → Nat → Mark → View → Prop :=
fun m g => pathFold (fun rest s w =>
  both (ltN (w zero) m) (both (eqB (g s (w zero)) lit)
    (rest (Take s (w zero)) (Tail w))))

def Number : Nat → Rule → Nat → Mark → View → Nat :=
fun m g => rankFold (fun q lab s w =>
  addN (sumTo (w zero) (Branch g (Tree m g q) s))
    (lab (Take s (w zero)) (Tail w)))

def Live : Mark → Mark → Mark :=
fun f s i => orB (f i) (s i)

def Required : Nat → Nat → Nat → Menu → Mark → Rule :=
fun t k m d f s i => andB (s i) (andB (f i) (Lock t k m d (Live f s) i))

def Drops : Mark → Rule :=
fun f s i => andB (s i) (notB (f i))

def AllowedNext : Nat → Nat → Nat → Menu → Mark → Rule :=
fun t k m d f s i => orB (Drops f s i) (Required t k m d f s i)

def Full : Nat → Nat → Nat → Menu → Mark → Nat → Mark → Nat :=
fun t k m d f => Tree m (AllowedNext t k m d f)

def Contains : Nat → Mark → Mark → Prop :=
fun m f s => EveryQuote.Sub m f s

def Denom : Nat → Nat → Nat → Menu → Mark → Nat :=
fun t k m d s => size m (Free t k m d s)

def Jump : Nat → Nat → Nat → Menu → Mark → Nat → Mark → Nat :=
fun t k m d f => countFold (fun q cost s =>
  choose (sameN (Denom t k m d s) zero)
    (Factorial (successor q))
    (quotient (times (successor q) (sumTo m (Branch (Drops f) cost s)))
      (Denom t k m d s)))

def Clock : Nat → View → View → Prop :=
fun m w r => both (Order m r) (allN (fun i => implies (ltN i m)
  (both (ltN (w i) m) (eqN (r (w i)) i))))

def Explains : Nat → Nat → Nat → Menu → Mark → View → Prop :=
fun t k m d f w => someMap (fun r =>
  both (Clock m w r) (Ends t k m d r f))

def Start : Nat → Nat → Nat → Menu → Mark → View → Nat :=
fun t k m d f => Number m (AllowedNext t k m d f) m Fresh

def Total : Nat → Nat → Nat → Menu → Mark → Nat :=
fun t k m d f => Jump t k m d f m Fresh

def Checked : Nat → Nat → Nat → Menu → Mark → Bool :=
fun t k m d f => notB (anyIndex m (fun i =>
  andB (notB (f i)) (Lock t k m d f i)))

def Answer : Nat → Nat → Nat → Menu → Mark → Nat :=
fun t k m d f => choose (Checked t k m d f) (Total t k m d f) zero

def RangeLaw : Prop :=
allN (fun m => allRule (fun g => allN (fun q => eachMark (fun s => allMap (fun w =>
  implies (Path m g q s w) (ltN (Number m g q s w) (Tree m g q s)))))))

def DisjointLaw : Prop :=
allN (fun m => allRule (fun g => allN (fun q => eachMark (fun s => allMap (fun w =>
  allMap (fun v =>
  implies (Path m g q s w) (implies (Path m g q s v)
    (implies (eqN (Number m g q s w) (Number m g q s v)) (Agree q w v)))))))))

def LabelLaw : Prop :=
allN (fun m => allRule (fun g => allN (fun q => eachMark (fun s => allN (fun z =>
  implies (ltN z (Tree m g q s)) (someMap (fun w =>
    both (Path m g q s w) (eqN (Number m g q s w) z))))))))

def ClockLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allMap (fun w =>
  implies (Path m (AllowedNext t k m d f) m Fresh w)
    (someMap (fun r => Clock m w r))))))))

def WalkLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allMap (fun w =>
  implies (Covers t k m d f)
    (iffP (Path m (AllowedNext t k m d f) m Fresh w) (Explains t k m d f w))))))))

def ForcedLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun q => eachMark (fun s => allN (fun i =>
  implies (eqN (size m s) (successor q)) (implies (ltN i m)
    (implies (eqB (Required t k m d f s i) lit)
      (eqN (Full t k m d f (successor q) s)
        (times (successor q) (Full t k m d f q (Take s i))))))))))))))

def SplitLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  eachMark (fun s =>
  implies (Covers t k m d f) (implies (Contains m f s)
    (eqN (size m s) (addN (Denom t k m d s) (size m (Required t k m d f s)))))))))))

def RecurrenceLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun q => eachMark (fun s =>
  implies (Covers t k m d f) (implies (Contains m f s)
    (implies (eqN (size m s) (successor q))
      (eqN (times (Denom t k m d s) (Full t k m d f (successor q) s))
        (times (successor q) (sumTo m (Branch (Drops f) (Full t k m d f q) s)))))))))))))

def StopLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  eachMark (fun s =>
  implies (Covers t k m d f) (implies (Contains m f s)
    (implies (eqN (Denom t k m d s) zero)
      (eqN (Full t k m d f (size m s) s) (Factorial (size m s)))))))))))

def JumpLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  allN (fun q => eachMark (fun s =>
  implies (Covers t k m d f) (implies (Contains m f s)
    (implies (eqN (size m s) q)
      (eqN (Jump t k m d f q s) (Full t k m d f q s)))))))))))

def TotalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (Covers t k m d f) (eqN (Total t k m d f)
    (Tree m (AllowedNext t k m d f) m Fresh)))))))

def IndexLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (Covers t k m d f)
    (both (allMap (fun w => implies (Explains t k m d f w)
      (ltN (Start t k m d f w) (Total t k m d f))))
      (allN (fun z => implies (ltN z (Total t k m d f))
        (someMap (fun w => both (Explains t k m d f w)
          (both (eqN (Start t k m d f w) z)
            (allMap (fun v => implies (Explains t k m d f v)
              (implies (eqN (Start t k m d f v) z) (Agree m w v)))))))))))))))

def PositiveLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (Covers t k m d f)
    (iffP (ltN zero (Total t k m d f)) (FinalOnly t k m d f)))))))

def UncoveredLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  implies (deny (Covers t k m d f))
    (allMap (fun w => deny (Explains t k m d f w))))))))

def GuardLaw : Prop :=
both (deny (Covers zero zero one Generalist (fun _ => off)))
    (eqN (Total zero zero one Generalist (fun _ => off)) one)

def SameLabelLaw : Prop :=
allN (fun m => allRule (fun g => allN (fun q => eachMark (fun s => allMap (fun w =>
  allMap (fun v =>
  implies (Agree q w v) (eqN (Number m g q s w) (Number m g q s v))))))))

def CheckLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  iffP (eqB (Checked t k m d f) lit) (Covers t k m d f))))))

def AnswerLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  both (allMap (fun w => implies (Explains t k m d f w)
    (ltN (Start t k m d f w) (Answer t k m d f))))
    (allN (fun z => implies (ltN z (Answer t k m d f))
      (someMap (fun w => both (Explains t k m d f w)
        (both (eqN (Start t k m d f w) z)
          (allMap (fun v => implies (Explains t k m d f v)
            (implies (eqN (Start t k m d f v) z) (Agree m w v))))))))))))))

def ExistsLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  iffP (ltN zero (Answer t k m d f)) (FinalOnly t k m d f))))))

private theorem add_prefix {i m : Nat} (f : View) (h : i≤m) : sumTo i f≤sumTo m f := by
  induction m with
  | zero => have : i=0 := by omega
            subst i;omega
  | succ m ih =>
    by_cases e : i=m+1
    · subst i;exact Nat.le_refl _
    · have := ih (by omega)
      rw [sumTo];omega

private theorem prefix_strict {i j : Nat} (f : View) (h : i<j) :
    sumTo i f+f i≤sumTo j f := add_prefix f h

private theorem convert (m : Nat) (f : View) (z : Nat) (hz : z<sumTo m f) :
    ∃i,i<m ∧ sumTo i f≤z ∧ z<sumTo i f+f i := by
  induction m with
  | zero => change z<0 at hz;omega
  | succ m ih =>
    rw [sumTo] at hz
    by_cases l : z<sumTo m f
    · obtain ⟨i,hi,p⟩ := ih l;exact ⟨i,by omega,p⟩
    · exact ⟨m,by omega,by omega,hz⟩

private theorem tree_step (m : Nat) (g : Rule) (q : Nat) (s : Mark) :
    Tree m g (q+1) s=sumTo m (Branch g (Tree m g q) s) := rfl

private theorem number_step (m : Nat) (g : Rule) (q : Nat) (s : Mark) (w : View) :
    Number m g (q+1) s w=sumTo (w 0) (Branch g (Tree m g q) s)+
      Number m g q (Take s (w 0)) (Tail w) := rfl

private theorem path_step (m : Nat) (g : Rule) (q : Nat) (s : Mark) (w : View) :
    Path m g (q+1) s w ↔ w 0<m ∧ g s (w 0)=true ∧ Path m g q (Take s (w 0)) (Tail w) := by
  rfl

private theorem path_range {m : Nat} {g : Rule} {q : Nat} {s : Mark} {w : View}
    (x : Path m g q s w) : Number m g q s w<Tree m g q s := by
  induction q generalizing s w with
  | zero => exact Nat.zero_lt_succ _
  | succ q ih =>
    obtain ⟨hi,on,r⟩ := (path_step _ _ _ _ _).mp x
    have h := ih r
    have cap := prefix_strict (Branch g (Tree m g q) s) hi
    have price : Branch g (Tree m g q) s (w 0)=Tree m g q (Take s (w 0)) := by
      simp [Branch,choose,on]
    rw [price] at cap
    rw [number_step,tree_step]
    omega

theorem range_law : RangeLaw := by
  intro m g q s w a;exact path_range a

private theorem contains_label {m : Nat} {g : Rule} {q : Nat} {s : Mark} {w : View}
    (x : Path m g (q+1) s w) :
    sumTo (w 0) (Branch g (Tree m g q) s)≤Number m g (q+1) s w ∧
    Number m g (q+1) s w < sumTo (w 0) (Branch g (Tree m g q) s) + Branch g (Tree m g q) s (w 0) := by
  obtain ⟨_,on,r⟩ := (path_step _ _ _ _ _).mp x
  rw [number_step]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (by simp only [Branch,choose,on,↓reduceIte];exact path_range r) _⟩

theorem disjoint_law : DisjointLaw := by
  intro m g q
  induction q with
  | zero =>
    intro s w v _ _ _ i hi
    exact False.elim (Nat.not_lt_zero _ hi)
  | succ q ih =>
    intro s w v yw yv eq
    change Number m g (q+1) s w=Number m g (q+1) s v at eq
    have lw := contains_label yw
    have lv := contains_label yv
    have first : w 0=v 0 := by
      rcases Nat.lt_trichotomy (w 0) (v 0) with a|a|a
      · have := prefix_strict (Branch g (Tree m g q) s) a;omega
      · exact a
      · have := prefix_strict (Branch g (Tree m g q) s) a;omega
    have a := ((path_step _ _ _ _ _).mp yw).2.2
    have b := ((path_step _ _ _ _ _).mp yv).2.2
    rw [number_step,number_step,first] at eq
    rw [first] at a
    intro i hi
    cases i with
    | zero => exact first
    | succ i => exact ih _ _ _ a b (Nat.add_left_cancel eq) i (Nat.lt_of_succ_lt_succ hi)

theorem label_law : LabelLaw := by
  intro m g q
  induction q with
  | zero =>
    intro s z l
    change z<1 at l
    have eq : z=0 := by omega
    subst z
    exact ⟨fun _ => 0,True.intro,rfl⟩
  | succ q ih =>
    intro s z l
    let cost := Branch g (Tree m g q) s
    obtain ⟨i,hi,low,high⟩ := convert m cost z l
    have on : g s i=true := by
      cases e : g s i with
      | true => rfl
      | false =>
        have p : cost i=0 := by simp [cost,Branch,choose,e,zero]
        omega
    have p : cost i=Tree m g q (Take s i) := by simp [cost,Branch,choose,on]
    obtain ⟨v,x,num⟩ := ih (Take s i) (z-sumTo i cost)
      (show z-sumTo i cost < Tree m g q (Take s i) by omega)
    let w : View := fun a => if a=0 then i else v (a-1)
    have tail : Tail w=v := by funext a;simp [Tail,w,successor]
    have first : w 0=i := rfl
    refine ⟨w,(path_step _ _ _ _ _).mpr ?_,?_⟩
    · rw [first,tail];exact ⟨hi,on,x⟩
    · unfold eqN at num ⊢
      rw [number_step,first,tail,num]
      exact Nat.add_sub_of_le low

private theorem hit {m : Nat} {f : View} (o : Order m f) {x : Nat} (l : x<m) :
    ∃ i, i<m ∧ f i=x := by
  apply Classical.byContradiction
  intro no
  let g : View := fun j => if j=0 then x else f (j-1)
  have a : CanLabel (m+1) m := by
    refine ⟨g,?_,(RunNames.label_law _ g).mpr ?_⟩
    · intro j hj
      cases j with
      | zero => exact l
      | succ j => exact o.1 j (Nat.lt_of_succ_lt_succ hj)
    · intro i j hi hj e
      cases i <;> cases j
      · rfl
      · exact False.elim (no ⟨_,Nat.lt_of_succ_lt_succ hj,Eq.symm e⟩)
      · exact False.elim (no ⟨_,Nat.lt_of_succ_lt_succ hi,e⟩)
      · exact congrArg Nat.succ (show _=_ from o.2 _ _ (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) e)
  exact Nat.not_succ_le_self m ((capacity_law _ _).mp a)

private theorem invert {m : Nat} {r : View} (ord : Order m r) :
    ∃w,Clock m w r ∧ Clock m r w := by
  have haveIndex : ∀i,∃ j,i<m → j<m ∧ r j=i := by
    intro i
    by_cases l : i<m
    · obtain ⟨j,jl,p⟩ := hit ord l
      exact ⟨j,fun _ => ⟨jl,p⟩⟩
    · exact ⟨0,fun hi => False.elim (l hi)⟩
  let w := fun i => Classical.choose (haveIndex i)
  have req : ∀i,i<m → w i<m ∧ r (w i)=i := fun i => Classical.choose_spec (haveIndex i)
  refine ⟨w,⟨ord,req⟩,⟨fun i l => (req i l).1,?_⟩,?_⟩
  · intro i j hi hj e
    exact Eq.trans (Eq.symm (req i hi).2) (Eq.trans (congrArg r e) (req j hj).2)
  · intro i hi
    have h := ord.1 i hi
    exact ⟨h,ord.2 _ _ (req _ h).1 hi (req _ h).2⟩

private theorem allowed_pending {t k m : Nat} {d : Menu} {f s : Mark} {i : Nat}
    (y : AllowedNext t k m d f s i=true) : s i=true := by
  cases e : s i with
  | true => rfl
  | false => simp [AllowedNext,Drops,Required,andB,orB,e] at y

private theorem entries {t k m q : Nat} {d : Menu} {f s : Mark} {w : View}
    (run : Path m (AllowedNext t k m d f) q s w) :
    (∀i,i<q → w i<m ∧ s (w i)=true) ∧ Separate q w := by
  induction q generalizing s w with
  | zero =>
    exact ⟨fun i h => False.elim (Nat.not_lt_zero i h),fun i _ h => False.elim (Nat.not_lt_zero i h)⟩
  | succ q ih =>
    obtain ⟨h,p,more⟩ := (path_step _ _ _ _ _).mp run
    obtain ⟨inTail,sep⟩ := ih more
    have later : ∀i,i<q → w (i+1)<m ∧ s (w (i+1))=true ∧ w 0≠w (i+1) := by
      intro i l
      have x := inTail i l
      have u : s (w (i+1))=true ∧ notB (sameN (w 0) (w (i+1)))=true :=
        (Bool.and_eq_true _ _).mp x.2
      refine ⟨x.1,u.1,?_⟩
      intro eq
      have v := u.2
      simp [eq,sameN,notB] at v
    constructor
    · intro i hi
      cases i with
      | zero => exact ⟨h,allowed_pending p⟩
      | succ i =>
        have l := later i (Nat.lt_of_succ_lt_succ hi)
        exact ⟨l.1,l.2.1⟩
    · intro i j hi hj e
      cases i <;> cases j
      · rfl
      · exact False.elim ((later _ (Nat.lt_of_succ_lt_succ hj)).2.2 e)
      · exact False.elim ((later _ (Nat.lt_of_succ_lt_succ hi)).2.2 (Eq.symm e))
      · exact congrArg Nat.succ (show _=_ from sep _ _ (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) e)

theorem clock_law : ClockLaw := by
  intro t k m d f w run
  obtain ⟨good,sep⟩ := entries run
  obtain ⟨r,_,cert⟩ := invert (m:=m) (r:=w) ⟨fun i hi => (good i hi).1,sep⟩
  exact ⟨r,cert⟩

private def reason (t k m : Nat) (d : Menu) (f : Mark) (r : View) (i : Nat) :=
  f i=true → ∃a,Timely t k m d r f i a

private theorem at_decision {t k m : Nat} {d : Menu} {f s : Mark} {r : View} {i : Nat}
    (hi : i<m) (pending : ∀x,x<m → (s x=true ↔ r i≤r x)) :
    AllowedNext t k m d f s i=true ↔ reason t k m d f r i := by
  have on := (pending i hi).mpr (Nat.le_refl _)
  have prior : ∀j,j<m → (Live f s j=false ↔ f j=false ∧ r j<r i) := by
    intro j hj
    have h := pending j hj
    cases u : s j <;> simp [Live,orB,u] at h ⊢ <;> omega
  cases e : f i with
  | false => simp [AllowedNext,Drops,orB,andB,notB,on,e,reason]
  | true =>
    simp only [AllowedNext,Drops,Required,orB,andB,notB,on,e,Bool.not_true,Bool.true_and,
      Bool.false_or,reason,true_implies]
    constructor
    · intro y
      obtain ⟨a,l,p,only⟩ := (lock_law _ _ _ _ _ _).mp y
      exact ⟨a,⟨l,p,fun j hj ne pass => ((prior _ hj).mp (only j hj ne pass)).1⟩,
        fun j hj ne pass => ((prior _ hj).mp (only j hj ne pass)).2⟩
    · rintro ⟨a,⟨l,p,old⟩,time⟩
      apply (lock_law _ _ _ _ _ _).mpr
      exact ⟨a,l,p,fun j hj ne pass => (prior _ hj).mpr ⟨old j hj ne pass,time j hj ne pass⟩⟩

private theorem suffix {t k m : Nat} {d : Menu} {f : Mark} {r : View}
    (ord : Order m r) (q p : Nat) (w : View) (s : Mark)
    (pending : ∀x,x<m → (s x=true ↔ p≤r x))
    (seq : ∀i,i<q → w i<m ∧ r (w i)=p+i) :
    Path m (AllowedNext t k m d f) q s w ↔ ∀i,i<q → reason t k m d f r (w i) := by
  induction q generalizing p s w with
  | zero => exact ⟨fun _ i hi => False.elim (Nat.not_lt_zero _ hi),fun _ => True.intro⟩
  | succ q ih =>
    obtain ⟨hi,rank⟩ := seq 0 (by omega)
    have step : AllowedNext t k m d f s (w 0)=true ↔ reason t k m d f r (w 0) := by
      apply at_decision hi
      simpa [rank] using pending
    have next : ∀x,x<m → (Take s (w 0) x=true ↔ p+1≤r x) := by
      intro x hx
      have eq : w 0=x ↔ r x=p := by
        constructor
        · rintro rfl;exact rank
        · intro e;exact ord.2 _ _ hi hx (Eq.trans rank e.symm)
      simp only [Take,andB,notB,sameN,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
        pending x hx,eq]
      omega
    have rest := ih (p+1) (Tail w) (Take s (w 0)) next (by
      intro i l
      have a := seq (i+1) (by omega)
      exact ⟨a.1,show r (w (i+1))=p+1+i by omega⟩)
    rw [path_step,step,rest]
    constructor
    · rintro ⟨_,u,v⟩ i l
      cases i with
      | zero => exact u
      | succ i => exact v i (Nat.lt_of_succ_lt_succ l)
    · intro y
      exact ⟨hi,y 0 (by omega),fun i l => y (i+1) (by omega)⟩

theorem walk_law : WalkLaw := by
  intro t k m d f w coverage
  constructor
  · intro walk
    obtain ⟨r,ord,direction⟩ := clock_law t k m d f w walk
    refine ⟨r,⟨ord,direction⟩,(receipt_law _ _ _ _ _ _ ord).mpr ⟨coverage,?_⟩⟩
    have all := (suffix ord m 0 w Fresh
      (fun _ _ => ⟨fun _ => Nat.zero_le _,fun _ => rfl⟩)
      (fun i hi => ⟨(direction _ hi).1,by rw [Nat.zero_add];exact (direction i hi).2⟩)).mp walk
    intro j hj
    have l : r j<m := ord.1 j hj
    have inv : w (r j)=j := ord.2 _ _ (direction _ l).1 hj (direction _ l).2
    rw [← inv]
    exact all _ l
  · rintro ⟨r,⟨ord,direction⟩,done'⟩
    have given := ((receipt_law _ _ _ _ _ _ ord).mp done').2
    exact (suffix ord m 0 w Fresh
      (fun _ _ => ⟨fun _ => Nat.zero_le _,fun _ => rfl⟩)
      (fun i hi => ⟨(direction _ hi).1,by rw [Nat.zero_add];exact (direction i hi).2⟩)).mpr
        (fun i hi => given (w i) (direction i hi).1)

private theorem sum_eq (n : Nat) {a b : View} (h : ∀i,i<n → a i=b i) :
    sumTo n a=sumTo n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo,sumTo,h _ (Nat.lt_succ_self _),ih (fun i l => h _ (Nat.lt_succ_of_lt l))]

private theorem sum_pair (n : Nat) (a b : View) :
    sumTo n (fun i => a i+b i)=sumTo n a+sumTo n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo,ih];omega

private theorem sum_scale (n p : Nat) (a : View) :
    sumTo n (fun i => p*a i)=p*sumTo n a := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo,sumTo,ih,Nat.mul_add]

private theorem unit_sum (n x p : Nat) :
    sumTo n (fun i => if i=x then p else 0)=(if x<n then p else 0) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo,ih]
    split <;> split <;> split <;> omega

private theorem as_sum (m : Nat) (s : Mark) (p : Nat) :
    sumTo m (fun i => if s i then p else 0)=size m s*p := by
  induction m with
  | zero => simp [size,sumTo]
  | succ m ih =>
    rw [size,sumTo,ih,Nat.add_mul]
    cases s m <;> simp

private theorem take_size {m i : Nat} {s : Mark} (hi : i<m) (yes : s i=true) :
    size m (Take s i)+1=size m s := by
  have eq : sumTo m (fun j => (if Take s i j then 1 else 0)+(if j=i then 1 else 0))=
      sumTo m (fun j => if s j then 1 else 0) := by
    apply sum_eq
    intro j _
    by_cases e : j=i
    · subst j;simp [Take,andB,notB,sameN,yes]
    · simp [Take,andB,notB,sameN,e,Ne.symm e]
  rw [sum_pair m (fun j => if Take s i j then 1 else 0) (fun j => if j=i then 1 else 0),
      as_sum,as_sum,unit_sum] at eq
  simpa [hi] using eq

private theorem positive {m i : Nat} {s : Mark} (hi : i<m) (yes : s i=true) : 0<size m s := by
  have := take_size hi yes
  omega

private theorem taken (s : Mark) (i : Nat) : Take s i i=false := by
  simp [Take,sameN,notB,andB]

private theorem skipped {i j : Nat} (s : Mark) (ne : i≠j) : Take s i j=s j := by
  simp [Take,sameN,ne,notB,andB]

private theorem commute (s : Mark) (i j : Nat) : Take (Take s i) j=Take (Take s j) i := by
  funext x
  simp only [Take,andB]
  cases s x <;> cases notB (sameN i x) <;> cases notB (sameN j x) <;> rfl

private theorem persist {t k m : Nat} {d : Menu} {f s : Mark} {i j : Nat}
    (ne : i≠j) (req : Required t k m d f s i=true) :
    Required t k m d f (Take s j) i=true := by
  simp only [Required,andB,Bool.and_eq_true] at req ⊢
  rw [skipped s (Ne.symm ne)]
  refine ⟨req.1,req.2.1,?_⟩
  obtain ⟨a,u,p,only⟩ := (lock_law _ _ _ _ _ _).mp req.2.2
  apply (lock_law _ _ _ _ _ _).mpr
  refine ⟨a,u,p,?_⟩
  intro x lx diff h
  have e : Live f s x=false := only x lx diff h
  simp [Live,orB] at e
  simp [Live,orB,Take,andB,e,eqB,off]

private theorem ignore {t k m : Nat} {d : Menu} {f s : Mark} {i j : Nat}
    (yes : f i=true) (ne : i≠j) :
    AllowedNext t k m d f (Take s i) j=AllowedNext t k m d f s j := by
  have live : Live f (Take s i)=Live f s := by
    funext x
    by_cases e : i=x
    · subst x;simp [Live,orB,yes]
    · simp [Live,skipped s e]
  simp only [AllowedNext,Drops,Required,skipped s ne,live]

private theorem full_step (t k m : Nat) (d : Menu) (f : Mark) (q : Nat) (s : Mark) :
    Full t k m d f (q+1) s =
      sumTo m (Branch (AllowedNext t k m d f) (Full t k m d f q) s) := rfl

theorem forced_law : ForcedLaw := by
  intro t k m d f q
  let g := AllowedNext t k m d f
  let F := Full t k m d f
  suffices goal : ∀ q s i,size m s=q+1 → i<m →
      Required t k m d f s i=true → F (q+1) s=(q+1)*F q (Take s i) from goal q
  intro l
  induction l with
  | zero =>
    intro s i len hi req
    have on : s i=true := ((Bool.and_eq_true _ _).mp req).1
    have small := take_size hi on
    have allowed : g s i=true := by simp [g,AllowedNext,orB,req]
    have eq : ∀j,j<m → Branch g (F 0) s j=(if j=i then 1 else 0) := by
      intro j hj
      by_cases same : j=i
      · subst j
        change choose (g s i) 1 zero=(if i=i then 1 else 0)
        simp [allowed,choose]
      · have no : g s j=false := by
          cases e : g s j with
          | false => rfl
          | true =>
            have t' : Take s i j=true := Eq.trans (skipped s (Ne.symm same)) (allowed_pending e)
            have := positive hj t'
            omega
        simp [Branch,no,same,choose,zero]
    change sumTo m (Branch g (F 0) s)=1*1
    rw [sum_eq m eq,unit_sum]
    simp [hi]
  | succ l ih =>
    intro s i len hi req
    have stay : f i=true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp req).2).1
    let value := F (l+1) (Take s i)
    let rest := Branch g (F l) (Take s i)
    have eq : ∀ j, j<m → Branch g (F (l+1)) s j=
        (if j=i then value else 0)+(l+1)*rest j := by
      intro j hj
      by_cases same : j=i
      · subst j
        have u : g s i=true := by simp [g,AllowedNext,orB,req]
        have no : g (Take s i) i=false := by
          simp [g,AllowedNext,Drops,Required,orB,andB,taken]
        simp [rest,Branch,u,no,choose,zero,value]
      · have ne := Ne.symm same
        have z : g (Take s i) j=g s j := ignore stay ne
        cases e : g s j with
        | false => simp [Branch,rest,choose,z,e,same,zero]
        | true =>
          have small := take_size hj (allowed_pending e)
          have move := ih (Take s j) i (by omega) hi (persist ne req)
          rw [commute s j i] at move
          simp [Branch,rest,choose,z,e,same,move]
    change sumTo m (Branch g (F (l+1)) s)=(l+1+1)*value
    rw [sum_eq m eq,sum_pair m (fun j => if j=i then value else 0) (fun j => (l+1)*rest j),
      unit_sum,sum_scale,ite_eq_left hi]
    change value+(l+1)*value=(l+1+1)*value
    rw [Nat.succ_mul (l+1) value,Nat.add_comm]

private theorem lock_on {m t k : Nat} {f s : Mark} {d : Menu} {i : Nat}
    (cover : Covers t k m d f) (incl : Contains m f s) (hi : i<m)
    (yes : Lock t k m d s i=true) : f i=true := by
  obtain ⟨a,l,u,only⟩ := (lock_law _ _ _ _ _ _).mp yes
  obtain ⟨x,hx,keep,matchX⟩ := cover a l ⟨i,hi,u⟩
  by_cases e : i=x
  · subst x;exact keep
  · exact Bool.noConfusion (Eq.trans (Eq.symm (only x hx e matchX)) (incl x hx keep))

private theorem lock_live {m t k : Nat} {f s : Mark} {d : Menu} {i : Nat}
    (incl : Contains m f s) :
    Lock t k m d (Live f s) i=Lock t k m d s i := by
  have eq : ∀j,j<m → Live f s j=s j := by
    intro j hj
    cases y : f j with
    | false => simp [Live,orB,y]
    | true =>
      have z : s j=true := incl j hj y
      simp [Live,orB,z]
  have yes : Lock t k m d (Live f s) i=true ↔ Lock t k m d s i=true := by
    constructor
    · intro h
      obtain ⟨a,l,u,v⟩ := (lock_law _ _ _ _ _ _).mp h
      exact (lock_law _ _ _ _ _ _).mpr
        ⟨a,l,u,fun j hj ne p => Eq.trans (eq j hj).symm (v _ hj ne p)⟩
    · intro h
      obtain ⟨a,l,u,v⟩ := (lock_law _ _ _ _ _ _).mp h
      exact (lock_law _ _ _ _ _ _).mpr
        ⟨a,l,u,fun j hj ne p => Eq.trans (eq j hj) (v _ hj ne p)⟩
  cases u : Lock t k m d (Live f s) i <;> cases v : Lock t k m d s i <;> simp [u,v] at yes ⊢

theorem split_law : SplitLaw := by
  intro t k m d f s cover incl
  suffices key : ∀n,n≤m → size n s =
      size n (Free t k m d s) + size n (Required t k m d f s) from key m (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro _;rfl
  | succ n ih =>
    intro l
    have eq : Required t k m d f s n=(s n && Lock t k m d s n) := by
      unfold Required
      rw [lock_live incl]
      cases u : Lock t k m d s n with
      | true => simp [andB,lock_on cover incl l u]
      | false => simp [andB]
    rw [size,size,size,eq,ih (by omega)]
    have defn : Free t k m d s n=(s n && !Lock t k m d s n) := rfl
    rw [defn]
    cases s n <;> cases Lock t k m d s n <;> simp <;> omega

theorem recurrence_law : RecurrenceLaw := by
  intro t k m d f q s coverage incl len
  let G := Full t k m d f (q+1) s
  let child := Full t k m d f q
  let must := Required t k m d f s
  let dcost := Branch (Drops f) child s
  let costs := Branch (AllowedNext t k m d f) child s
  have part : ∀ i, i<m → (q+1)*costs i=(q+1)*dcost i+(if must i then G else 0) := by
    intro i hi
    by_cases req : must i=true
    · have on : f i=true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp req).2).1
      have y : AllowedNext t k m d f s i=true := by
        change (Drops f s i || must i)=true
        simp [req]
      have z : Drops f s i=false := by simp [Drops,on,andB,notB]
      have value : G=(q+1)*child (Take s i) := forced_law _ _ _ _ _ _ _ _ len hi req
      simp [costs,dcost,Branch,choose,y,z,req,zero,value]
    · have no : Required t k m d f s i=false := by
        cases a : Required t k m d f s i
        · rfl
        · exact False.elim (req a)
      simp [costs,dcost,Branch,AllowedNext,orB,no,req]
  have price := sum_eq m part
  rw [sum_scale,sum_pair m (fun i => (q+1)*dcost i) (fun i => if must i then G else 0),
      sum_scale,as_sum] at price
  change (q+1)*G=(q+1)*sumTo m dcost+size m must*G at price
  have count : q+1=Denom t k m d s + size m must :=
    Eq.trans (Eq.symm len) (split_law t k m d f s coverage incl)
  have eq := congrArg (fun x => x*G) count
  change (q+1)*G=(Denom t k m d s + size m must)*G at eq
  rw [price,Nat.add_mul (Denom t k m d s) (size m must) G] at eq
  exact Eq.symm (Nat.add_right_cancel eq)

private theorem pick {m : Nat} {s : Mark} (non : 0<size m s) :
    ∃i,i<m ∧ s i=true := by
  induction m with
  | zero => exact False.elim (Nat.lt_irrefl 0 non)
  | succ m ih =>
    rw [size] at non
    cases e : s m with
    | true => exact ⟨m,by omega,e⟩
    | false =>
      have l : 0<size m s := by simpa [e] using non
      obtain ⟨i,hi,u⟩ := ih l
      exact ⟨i,by omega,u⟩

private theorem all_forced {t k m : Nat} {d : Menu} {f : Mark} (q : Nat)
    (s : Mark) (count : size m s=q)
    (forced : ∀i,i<m → s i=true → Required t k m d f s i=true) :
    Full t k m d f q s=Factorial q := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    obtain ⟨i,hi,yes⟩ := pick (s:=s) (m:=m) (by omega)
    have tail : size m (Take s i)=q := by have := take_size hi yes;omega
    have all : ∀j,j<m → Take s i j=true → Required t k m d f (Take s i) j=true := by
      intro j hj on
      by_cases eq : i=j
      · subst j;simp [taken] at on
      · rw [skipped _ eq] at on
        exact persist (Ne.symm eq) (forced j hj on)
    have h : Full t k m d f (q+1) s=(q+1)*Full t k m d f q (Take s i) :=
      forced_law _ _ _ _ _ _ _ _ count hi (forced _ hi yes)
    rw [h,ih _ tail all,Nat.mul_comm];rfl

theorem stop_law : StopLaw := by
  intro t k m d f s cover incl end'
  apply all_forced _ _ rfl
  intro i hi y
  have locked : Lock t k m d s i=true := by
    cases a : Lock t k m d s i with
    | true => rfl
    | false =>
      have z : Free t k m d s i=true := by simp [Free,y,andB,notB,a]
      have v := positive hi z
      change size m (Free t k m d s)=0 at end'
      omega
  unfold Required
  rw [lock_live incl]
  simp [y,locked,lock_on cover incl hi locked,andB]

theorem jump_law : JumpLaw := by
  intro t k m d f q
  induction q with
  | zero => intro s _ _ _;rfl
  | succ q ih =>
    intro s cover incl l
    change size m s=q+1 at l
    let next := Branch (Drops f) (Jump t k m d f q) s
    let ref := Branch (Drops f) (Full t k m d f q) s
    have eq : sumTo m next=sumTo m ref := by
      apply sum_eq
      intro i hi
      cases e : Drops f s i with
      | false => simp [next,ref,Branch,e,choose]
      | true =>
        have y : s i=true ∧ f i=false := by simpa [Drops,andB,notB] using e
        have keep : Contains m f (Take s i) := by
          intro j hj on
          have ne : i≠j := by rintro rfl;exact Bool.noConfusion (Eq.trans y.2.symm on)
          exact Eq.trans (skipped s ne) (incl _ hj on)
        have sz : size m (Take s i)=q := by have := take_size hi y.1;omega
        have z := ih _ cover keep sz
        unfold eqN at z
        simp only [next,ref,Branch,z]
    let b := Denom t k m d s
    change (if decide (b=0) then Factorial (q+1) else ((q+1)*sumTo m next)/b)=Full t k m d f (q+1) s
    by_cases empty : b=0
    · simp only [empty,decide_true,↓reduceIte]
      rw [← l];exact Eq.symm (stop_law t k m d f s cover incl empty)
    · have cost : b*Full t k m d f (q+1) s=(q+1)*sumTo m ref :=
        recurrence_law _ _ _ _ _ _ _ cover incl l
      simp only [decide_eq_true_eq,ite_eq_right empty,eq,← cost]
      exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero empty)

private theorem fresh_size (m : Nat) : size m Fresh=m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [size,ih];rfl

theorem total_law : TotalLaw := by
  intro t k m d f cover
  exact jump_law _ _ _ _ _ _ _ cover (fun _ _ _ => rfl) (fresh_size m)

theorem index_law : IndexLaw := by
  intro t k m d f cover
  have eq := total_law _ _ _ _ _ cover
  unfold eqN at eq
  rw [eq]
  constructor
  · intro w accepted
    exact range_law _ _ _ _ _ ((walk_law _ _ _ _ _ _ cover).mpr accepted)
  · intro z l
    obtain ⟨w,valid,num⟩ := label_law _ _ _ _ _ l
    refine ⟨w,(walk_law _ _ _ _ _ _ cover).mp valid,num,?_⟩
    intro v plays same
    exact disjoint_law _ _ _ _ _ _ valid ((walk_law _ _ _ _ _ _ cover).mpr plays)
      (Eq.trans num (Eq.symm same))

theorem positive_law : PositiveLaw := by
  intro t k m d f cover
  obtain ⟨bound,labels⟩ := index_law t k m d f cover
  constructor
  · intro l
    obtain ⟨w,⟨r,ord,ok⟩,_⟩ := labels 0 l
    exact (reach_law _ _ _ _ _).mpr ⟨r,ord.1,ok⟩
  · intro valid
    obtain ⟨r,ord,ok⟩ := (reach_law _ _ _ _ _).mp valid
    obtain ⟨w,c,_⟩ := invert ord
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (bound w ⟨r,c,ok⟩)

theorem uncovered_law : UncoveredLaw := by
  rintro t k m d f no w ⟨r,clock,yes⟩
  exact no (((receipt_law _ _ _ _ _ _ clock.1).mp yes).1)

theorem guard_law : GuardLaw := by
  refine ⟨?_,rfl⟩
  intro cover
  obtain ⟨_,_,y,_⟩ := cover (fun _ => false) (Nat.le_refl 0)
    ⟨0,Nat.zero_lt_succ _,fun _ _ _ => rfl⟩
  exact Bool.noConfusion y
theorem same_label_law : SameLabelLaw := by
  intro m g q
  induction q with
  | zero => intro s w v _;rfl
  | succ q ih =>
    intro s w v eq
    have x : w 0=v 0 := eq 0 (Nat.zero_lt_succ _)
    have tail : Agree q (Tail w) (Tail v) := fun i hi => eq (i+1) (Nat.succ_lt_succ hi)
    unfold eqN
    rw [number_step,number_step,x,ih _ _ _ tail]

private theorem no_missing (m : Nat) (p : Mark) :
    anyIndex m p=false ↔ ∀i,i<m → p i=false := by
  induction m with
  | zero => simp [anyIndex]
  | succ m ih =>
    rw [anyIndex,Bool.or_eq_false_iff,ih]
    constructor
    · rintro ⟨a,b⟩ i hi
      by_cases e : i=m
      · subst i;exact b
      · exact a i (by omega)
    · exact fun f => ⟨fun i hi => f i (Nat.lt_succ_of_lt hi),f m (Nat.lt_succ_self _)⟩

theorem check_law : CheckLaw := by
  intro t k m d f
  simp only [eqB,lit,Checked,notB,Bool.not_eq_true',no_missing]
  constructor
  · rintro ok a l ⟨i,hi,pass⟩
    by_cases on : f i=true
    · exact ⟨i,hi,on,pass⟩
    · have no : Lock t k m d f i=false := by simpa [andB,on] using ok i hi
      obtain ⟨j,hj,_,yes,u⟩ := replacement_law _ _ _ _ _ _ _ no l pass
      exact ⟨j,hj,yes,u⟩
  · intro cover i hi
    cases y : Lock t k m d f i with
    | true => simp [andB,lock_on cover (fun _ _ u => u) hi y]
    | false => simp [andB]

theorem answer_law : AnswerLaw := by
  intro t k m d f
  cases h : Checked t k m d f with
  | true =>
    simp only [Answer,choose,h,↓reduceIte]
    exact index_law _ _ _ _ _ ((check_law _ _ _ _ _).mp h)
  | false =>
    have miss : ¬Covers t k m d f := fun y =>
      Bool.noConfusion (Eq.trans h.symm ((check_law _ _ _ _ _).mpr y))
    simp only [Answer,choose,h,Bool.false_eq_true,↓reduceIte]
    exact ⟨fun w e => False.elim (uncovered_law _ _ _ _ _ miss w e),
      fun i l => False.elim (Nat.not_lt_zero i l)⟩

theorem exists_law : ExistsLaw := by
  intro t k m d f
  constructor
  · intro l
    obtain ⟨w,⟨r,c,y⟩,_⟩ := (answer_law t k m d f).2 0 l
    exact (reach_law _ _ _ _ _).mpr ⟨r,c.1,y⟩
  · intro final
    have yes : Checked t k m d f=true := (check_law _ _ _ _ _).mpr final.1
    simp only [Answer,choose,yes,↓reduceIte]
    exact (positive_law _ _ _ _ _ final.1).mpr final

end ForgottenOrder
