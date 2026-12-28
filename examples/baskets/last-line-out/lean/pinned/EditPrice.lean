import Overcount

/-! How many review orders change after one line or one member goes missing? -/
namespace EditPrice
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore Overcount

def Miss : Nat → Nat → Menu → Mark → Bool :=
fun n m d u => notB (Accepts n m d (Opposite u))

def Full : Nat → Nat → Menu → Mark → Prop :=
fun n m d u => eachMark (fun a =>
   implies (Minimal n m d a) (deny (EveryQuote.Sub m a u)))

def Omitted : Nat → Nat → Menu → Mark → Mark → Prop :=
fun n m d s u => eachMark (fun a => implies (Minimal n m d a)
    (implies (EveryQuote.Sub m a u) (EqualOn m a s)))

def Shortened : Nat → Nat → Menu → Mark → Nat → Mark → Prop :=
fun n m d s x u => both (Omitted n m d s u)
    (deny (EveryQuote.Sub m (Erase s x) u))

def ValidEdit : Nat → Nat → Menu → Mark → Nat → Bool → Prop :=
fun n m d s x b => both (Minimal n m d s)
    (implies (eqB b lit) (both (ltN x m) (eqB (s x) lit)))

def Base : Mark → Nat → Bool → Mark :=
fun s x b i => bitIf b (Erase s x i) (s i)

def Enlarge : Mark → Nat → Mark :=
fun s j i => orB (sameN i j) (s i)

def Needed : Nat → Nat → Menu → Mark → Mark → Prop :=
fun n m d s u => allN (fun j => implies (ltN j m)
   (implies (eqB (s j) lit) (deny (Meets n m d (Erase u j)))))

def Clear : Nat → Nat → Menu → Mark → Bool → Mark → Bool :=
fun n m d s b u => bitIf b (notB (Miss n m d u))
   (notB (anyIndex m (fun j => andB (s j) (Miss n m d (Erase u j)))))

def Flips : Nat → Nat → Menu → Mark → Nat → Bool → Mark → Bool :=
fun n m d s x b u => andB (FitsInside m (Base s x b) u) (Clear n m d s b u)

def Payment : Nat → Nat → Menu → Mark → Nat → Bool → Pay :=
fun n m d s x b e => PayIf (Flips n m d s x b (Opposite e))

def Cost : Nat → Nat → Menu → Mark → Nat → Bool → Nat :=
fun n m d s x b => Weighted m (Payment n m d s x b)

def NoExtra : Nat → Nat → Menu → Mark → Nat → Bool → Prop :=
fun n m d s x b => allN (fun j => implies (ltN j m)
   (implies (eqB (Base s x b j) off)
     (eqB (Flips n m d s x b (Enlarge (Base s x b) j)) off)))

def CE : Mark :=
fun i => orB (sameN i two) (sameN i four)

def DE : Mark :=
fun i => orB (sameN i three) (sameN i four)

def BD : Mark :=
fun i => orB (sameN i one) (sameN i three)

def Dozen : Nat :=
times two six

def Critical : Nat → Nat → Menu → Mark → Mark :=
fun n m d u j => andB (u j) (notB (Miss n m d (Erase u j)))

def MissLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun u =>
  iffP (eqB (Miss n m d u) lit) (Meets n m d u)))))

def SmallLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun u =>
  implies (Meets n m d u)
    (someRead (fun a => both (Minimal n m d a) (EveryQuote.Sub m a u)))))))

def FullLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun u =>
  iffP (Full n m d u) (deny (Meets n m d u))))))

def ReviewLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  implies (Order (successor m) r)
    (iffP (Survives t k m d r) (Full (Ways t k) m (Rivals t k d) (Opposite (Early r)))))))))

def OnlyLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => eachMark (fun u =>
  implies (Minimal n m d s)
    (iffP (both (deny (Full n m d u)) (Omitted n m d s u))
       (both (EveryQuote.Sub m s u) (Needed n m d s u))))))))

def DropLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => eachMark (fun u =>
  implies (Minimal n m d s)
    (iffP (eqB (Flips n m d s zero off u) lit)
      (both (deny (Full n m d u)) (Omitted n m d s u))))))))

def TrimLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => eachMark (fun u =>
  iffP (eqB (Flips n m d s x lit u) lit)
    (both (Full n m d u) (deny (Shortened n m d s x u)))))))))

def TurnLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => eachMark (fun u =>
  both (implies (Full n m d u) (Omitted n m d s u))
    (implies (Shortened n m d s x u) (Full n m d u))))))))

def ShiftLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => eachMark (fun u =>
  implies (ValidEdit n m d s x lit)
    (implies (eqB (Flips n m d s zero off u) lit)
       (eqB (Flips n m d s x lit (Erase u x)) lit))))))))

def IntervalLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b => eachMark (fun u => eachMark (fun h =>
  implies (EveryQuote.Sub m (Base s x b) h)
    (implies (EveryQuote.Sub m h u) (implies (eqB (Flips n m d s x b u) lit)
       (eqB (Flips n m d s x b h) lit)))))))))))

def BaseLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b =>
  implies (ValidEdit n m d s x b)
   (eqB (Flips n m d s x b (Base s x b)) lit)))))))

def PriceLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b =>
  eqN (Tally m (Payment n m d s x b)) (Cost n m d s x b)))))))

def PointLaw : Prop :=
allN (fun m => eachPay (fun f => eachMark (fun s =>
  implies (Scope m f)
    (both (leN (f s) (splitPay m f))
      (iffP (eqN (splitPay m f) (f s))
        (eachMark (fun u => implies (ltN zero (f u)) (EqualOn m u s))))))))

def FloorLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b =>
  implies (ValidEdit n m d s x b)
    (leN (Weight m (Base s x b)) (Cost n m d s x b))))))))

def NeighborsLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b =>
  implies (ValidEdit n m d s x b)
    (iffP (eqN (Cost n m d s x b) (Weight m (Base s x b)))
      (NoExtra n m d s x b))))))))

def PositiveLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allN (fun x => allB (fun b =>
  implies (ValidEdit n m d s x b) (ltN zero (Cost n m d s x b))))))))

def PartitionLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s =>
  implies (Minimal n m d s) (implies (NoSharing n m d)
    (implies (allN (fun j => implies (ltN j m)
       (someN (fun i => both (ltN i n) (eqB (d i j) lit)))))
      (eqN (Cost n m d s zero off) (Weight m s))))))))

def BlueLaw : Prop :=
both (eqN (Cost four five Blue BD zero off) (times three Dozen))
    (both (eqN (Cost four five Blue CE zero off) (times five Dozen))
       (eqN (Cost four five Blue DE zero off) (times two Dozen)))

def GoldLaw : Prop :=
both (eqN (Cost four five Gold CE zero off) (times two Dozen))
    (both (eqN (Cost four five Blue CE four lit) (times six Dozen))
      (eqN (Cost four five Gold CE four lit) (times (successor six) Dozen)))

def CriticalLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => eachMark (fun u =>
  implies (Minimal n m d s)
    (iffP (eqB (Flips n m d s zero off u) lit)
     (EqualOn m (Critical n m d u) s)))))))

def CoreLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun u =>
  iffP (Meets n m d (Critical n m d u))
   (Minimal n m d (Critical n m d u))))))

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

private theorem same {m : Nat} {s u : Mark} (a : EveryQuote.Sub m s u)
    (b : EveryQuote.Sub m u s) : EqualOn m s u := by
  intro j l
  have x : s j=true ↔ u j=true := ⟨a _ l,b _ l⟩
  change s j=u j
  cases q : s j <;> cases v : u j <;> simp_all

private theorem monotone {n m : Nat} {d : Menu} {s u : Mark}
    (a : EveryQuote.Sub m s u) (b : Meets n m d s) : Meets n m d u := by
  intro i l
  obtain ⟨j,h,y,on⟩ := b _ l
  exact ⟨j,h,y,a _ h on⟩

private theorem erase_on (s : Mark) (j i : Nat) :
    Erase s j i=true ↔ s i=true ∧ j≠i := by simp [Erase,andB,sameN,notB]

private theorem erase_size {m j : Nat} {s : Mark} (l : j<m) (on : s j=true) :
    size m (Erase s j)<size m s := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [size,size]
    by_cases e : j=m
    · subst j
      have same : size m (Erase s m)=size m s := by
        have point : ∀i,i<m → Erase s m i=s i := by
          intro i hi
          simp [Erase,andB,sameN,notB,Nat.ne_of_gt hi]
        suffices all : ∀k,k≤m → size k (Erase s m)=size k s from all m (Nat.le_refl _)
        intro k
        induction k with
        | zero => intro _;rfl
        | succ k u =>
          intro km;rw [size,size,point k km,u (by omega)]
      rw [same,show Erase s m m=false by simp [Erase,andB,notB,sameN],on];simp
    · have lt := ih (by omega)
      have same : Erase s j m=s m := by simp [Erase,andB,notB,sameN,e]
      rw [same];omega

private theorem negate {x : Bool} : notB x=true ↔ ¬x=true := by cases x <;> decide

theorem miss_law : MissLaw := by
  intro n m d u
  change notB (Accepts n m d (Opposite u))=true ↔ Meets n m d u
  rw [negate]
  constructor
  · intro no i l
    apply Classical.byContradiction;intro none
    apply no;apply (witness_law _ _ _ _).mpr
    refine ⟨i,l,?_⟩
    intro j hj on
    apply negate.mpr
    exact fun y => none ⟨j,hj,on,y⟩
  · intro hits yes
    obtain ⟨i,l,sub⟩ := (witness_law _ _ _ _).mp yes
    obtain ⟨j,hj,on,y⟩ := hits i l
    exact negate.mp (sub j hj on) y

theorem small_law : SmallLaw := by
  intro n m d
  suffices aux : ∀k,∀u:Mark,size m u≤k → Meets n m d u →
      ∃a,Minimal n m d a ∧ EveryQuote.Sub m a u from
    fun u => aux _ u (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u le hit
    by_cases rem : ∃j,j<m ∧ u j=true ∧ Meets n m d (Erase u j)
    · obtain ⟨j,l,y,again⟩ := rem
      obtain ⟨a,v,s⟩ := ih (size m (Erase u j)) (Nat.lt_of_lt_of_le (erase_size l y) le)
        _ (Nat.le_refl _) again
      exact ⟨a,v,fun i hi on => ((erase_on _ _ _).mp (s i hi on)).1⟩
    · exact ⟨u,(Overcount.delete_law _ _ _ _).mpr ⟨hit,fun j l y z => rem ⟨j,l,y,z⟩⟩,fun _ _ y => y⟩

theorem full_law : FullLaw := by
  intro n m d u
  constructor
  · intro passes hit
    obtain ⟨a,small,sub⟩ := small_law _ _ _ _ hit
    exact passes _ small sub
  · intro no a small sub
    exact no (monotone sub small.1)

theorem review_law : ReviewLaw := by
  intro t k m d r ord
  have target : Opposite (Opposite (Early r))=Early r := by
    funext j;simp [Opposite,notB]
  refine Iff.trans (SameScore.decision_law _ _ _ _ _ ord)
    (Iff.trans ?_ (Iff.symm (full_law _ _ _ _)))
  have h := miss_law (Ways t k) m (Rivals t k d) (Opposite (Early r))
  unfold iffP eqB Miss at h
  dsimp only at h
  rw [target] at h
  change _ ↔ ¬Meets (Ways t k) m (Rivals t k d) (Opposite (Early r))
  rw [← h]
  cases Accepts (Ways t k) m (Rivals t k d) (Early r) <;> simp [eqB,notB,lit]

private theorem equal_hits {m : Nat} {s u : Mark} (eq : EqualOn m s u) :
    EveryQuote.Sub m s u := fun j l y => Eq.trans (Eq.symm (eq j l)) y

private theorem same_flip {m : Nat} {s u : Mark} (eq : EqualOn m s u) :
    EqualOn m u s := fun j l => Eq.symm (eq j l)

private theorem include_erased {m : Nat} {a u : Mark} {x : Nat}
    (part : EveryQuote.Sub m a u) (gone : a x=false) : EveryQuote.Sub m a (Erase u x) := by
  intro i l y
  refine (erase_on _ _ _).mpr ⟨part i l y,?_⟩
  intro e;subst i
  exact Bool.noConfusion (Eq.trans gone.symm y)

theorem only_law : OnlyLaw := by
  intro n m d s u small
  constructor
  · rintro ⟨no,other⟩
    have hit : Meets n m d u := Classical.byContradiction (fun neg => no ((full_law _ _ _ _).mpr neg))
    obtain ⟨a,ma,sub⟩ := small_law _ _ _ _ hit
    have eq := other _ ma sub
    refine ⟨fun j l y => sub _ l (Eq.trans (eq _ l) y),?_⟩
    intro j l y again
    obtain ⟨v,mv,part⟩ := small_law _ _ _ _ again
    have link := other v mv (fun h lh on => ((erase_on _ _ _).mp (part h lh on)).1)
    exact ((erase_on _ _ _).mp (part j l (Eq.trans (link _ l) y))).2 rfl
  · rintro ⟨sub,need⟩
    refine ⟨fun pass => pass s small sub,?_⟩
    intro a ma above
    apply same_flip
    apply ma.2 _ small.1
    intro j l y
    change a j=true
    cases e : a j with
    | true => rfl
    | false => exact False.elim (need j l y (monotone (include_erased above e) ma.1))

private theorem cut_test (n m : Nat) (d : Menu) (s u : Mark) :
    Clear n m d s false u=true ↔ Needed n m d s u := by
  change notB (anyIndex m (fun j => andB (s j) (Miss n m d (Erase u j))))=true ↔ _
  rw [negate,any_ok]
  constructor
  · intro no j l y h
    exact no ⟨j,l,(Bool.and_eq_true _ _).mpr ⟨y,(miss_law _ _ _ _).mpr h⟩⟩
  · rintro needed ⟨j,l,a⟩
    obtain ⟨y,q⟩ := (Bool.and_eq_true _ _).mp a
    exact needed _ l y ((miss_law _ _ _ _).mp q)

private theorem keep_test (n m : Nat) (d : Menu) (s u : Mark) :
    Clear n m d s true u=true ↔ ¬Meets n m d u :=
  Iff.trans negate (not_congr (miss_law _ _ _ _))

private theorem flip_test (n m : Nat) (d : Menu) (s : Mark) (x : Nat) (b : Bool) (u : Mark) :
    Flips n m d s x b u=true ↔ EveryQuote.Sub m (Base s x b) u ∧ Clear n m d s b u=true := by
  unfold Flips andB
  rw [Bool.and_eq_true]
  exact and_congr_left (fun _ => inside_law _ _ _)

theorem drop_law : DropLaw := by
  intro n m d s u small
  refine Iff.trans (flip_test _ _ _ _ _ _ _) (Iff.trans ?_ (Iff.symm (only_law _ _ _ _ _ small)))
  exact and_congr_right (fun _ => cut_test _ _ _ _ _)

theorem turn_law : TurnLaw := by
  intro n m d s x u
  constructor
  · exact fun full a small sub => False.elim (full _ small sub)
  · rintro ⟨others,missing⟩ a small sub
    have eq := others _ small sub
    exact missing (fun j l on => sub j l (Eq.trans (eq _ l) ((erase_on _ _ _).mp on).1))

theorem trim_law : TrimLaw := by
  intro n m d s x u
  constructor
  · intro yes
    obtain ⟨sub,ok⟩ := (flip_test _ _ _ _ _ _ _).mp yes
    exact ⟨(full_law _ _ _ _).mpr ((keep_test _ _ _ _ _).mp ok),fun short => short.2 sub⟩
  · rintro ⟨pass,short⟩
    apply (flip_test _ _ _ _ _ _ _).mpr
    refine ⟨?_,(keep_test _ _ _ _ _).mpr ((full_law _ _ _ _).mp pass)⟩
    exact Classical.byContradiction (fun h => short ⟨(turn_law n m d s x u).1 pass,h⟩)

theorem shift_law : ShiftLaw := by
  intro n m d s x u valid yes
  obtain ⟨sub,need⟩ := (flip_test _ _ _ _ _ _ _).mp yes
  obtain ⟨l,y⟩ := valid.2 rfl
  apply (flip_test _ _ _ _ _ _ _).mpr
  refine ⟨?_,(keep_test _ _ _ _ _).mpr ((cut_test _ _ _ _ _).mp need x l y)⟩
  intro j h on
  obtain ⟨a,b⟩ := (erase_on s x j).mp on
  exact (erase_on _ _ _).mpr ⟨sub _ h a,b⟩

private theorem lift_erase {m x : Nat} {h u : Mark} (sub : EveryQuote.Sub m h u) :
    EveryQuote.Sub m (Erase h x) (Erase u x) := by
  intro j l on
  obtain ⟨a,b⟩ := (erase_on _ _ _).mp on
  exact (erase_on _ _ _).mpr ⟨sub _ l a,b⟩

theorem interval_law : IntervalLaw := by
  intro n m d s x b u h base sub yes
  apply (flip_test _ _ _ _ _ _ _).mpr
  have ok := ((flip_test _ _ _ _ _ _ _).mp yes).2
  refine ⟨base,?_⟩
  cases b with
  | false =>
    have need := (cut_test _ _ _ _ _).mp ok
    exact (cut_test _ _ _ _ _).mpr (fun j l y h => need j l y (monotone (lift_erase sub) h))
  | true => exact (keep_test _ _ _ _ _).mpr (fun h => (keep_test _ _ _ _ _).mp ok (monotone sub h))

theorem base_law : BaseLaw := by
  intro n m d s x b valid
  have no := ((Overcount.delete_law _ _ _ _).mp valid.1).2
  apply (flip_test _ _ _ _ _ _ _).mpr
  refine ⟨fun _ _ y => y,?_⟩
  cases b with
  | false => exact (cut_test _ _ _ _ _).mpr no
  | true => exact (keep_test _ _ _ _ _).mpr (no x (valid.2 rfl).1 (valid.2 rfl).2)

private theorem transfer {n m d s x b u h} (e : EqualOn m u h)
    (y : Flips n m d s x b u=true) : Flips n m d s x b h=true := by
  have req := ((flip_test _ _ _ _ _ _ _).mp y).1
  exact interval_law n m d s x b u h
    (fun j l on => (equal_hits e) j l (req _ l on)) (equal_hits (same_flip e)) y

private theorem varies {n m d s x b u h} (e : EqualOn m u h) :
    Flips n m d s x b u=Flips n m d s x b h := by
  have w : Flips n m d s x b u=true ↔ Flips n m d s x b h=true :=
    ⟨transfer e,transfer (same_flip e)⟩
  cases i : Flips n m d s x b u <;> cases j : Flips n m d s x b h <;> simp_all

private theorem op_m {m : Nat} {u v : Mark} (e : EqualOn m u v) :
    EqualOn m (Opposite u) (Opposite v) :=
  fun i l => congrArg notB (e i l)

private theorem pay_scope (n m : Nat) (d : Menu) (s : Mark) (x : Nat) (b : Bool) :
    Scope m (Payment n m d s x b) :=
  fun _ _ e => congrArg PayIf (varies (n:=n) (m:=m) (d:=d) (s:=s) (x:=x) (b:=b) (op_m e))

theorem price_law : PriceLaw := by
  intro n m d s x b
  exact weight_law _ _ (pay_scope n m d s x b)

private def mark (s : Mark) (m : Nat) (b : Bool) : Mark :=
  fun i => if i=m then b else s i

private def pair (m : Nat) (f : Pay) : Pay :=
  fun s => f (mark s m false)+f (mark s m true)

private theorem mark_eq {m : Nat} {s u : Mark} {b : Bool} (e : EqualOn m s u) :
    EqualOn (m+1) (mark s m b) (mark u m b) := by
  intro j h
  change j<m+1 at h
  by_cases z : j=m
  · subst j;exact Eq.trans (ite_eq_left rfl) (Eq.symm (ite_eq_left rfl))
  · simpa [eqB,mark,z] using (show s j=u j from e j (by change j<m;omega))

private theorem pair_scope {m : Nat} {f : Pay} (localF : Scope (m+1) f) : Scope m (pair m f) := by
  intro s u e
  change f (mark s m false)+f (mark s m true)=f (mark u m false)+f (mark u m true)
  rw [localF _ _ (mark_eq (b:=false) e),localF _ _ (mark_eq (b:=true) e)]

private theorem marked (s : Mark) (m : Nat) : mark s m (s m)=s := by
  funext j
  unfold mark;split
  · next e => subst j;rfl
  · rfl

private theorem pair_eq (s : Mark) (m : Nat) (f : Pay) :
    pair m f s=f s+f (mark s m (!s m)) := by
  have v := marked s m
  unfold pair
  cases e : s m <;> rw [e] at v <;> simp [v,Nat.add_comm]

private theorem begin_eq {m : Nat} {u s : Mark} (e : EqualOn (m+1) u s) : EqualOn m u s :=
  fun j l => e j (Nat.lt_succ_of_lt l)

theorem point_law : PointLaw := by
  intro m
  induction m with
  | zero =>
    intro f s sc
    have z : splitPay 0 f=f s := sc (fun _ => false) s (fun _ h => False.elim (Nat.not_lt_zero _ h))
    exact ⟨Nat.le_of_eq z.symm,fun _ _ _ _ h => False.elim (Nat.not_lt_zero _ h),fun _ => z⟩
  | succ m ih =>
    intro f s sc
    have localPair := pair_scope sc
    have step : splitPay (m+1) f=splitPay m (pair m f) := rfl
    obtain ⟨small,sole⟩ := ih (pair m f) s localPair
    change pair m f s≤splitPay m (pair m f) at small
    have z := pair_eq s m f
    have lo : f s≤pair m f s := by omega
    refine ⟨Nat.le_trans lo small,?_,?_⟩
    · intro e u hu
      change splitPay (m+1) f=f s at e
      change 0<f u at hu
      have p : 0<pair m f u := by rw [pair_eq];omega
      have eq := sole.mp (show splitPay m (pair m f)=pair m f s by omega) u p
      have atM : u m=s m := by
        by_cases cmp : u m=s m
        · exact cmp
        · have ne : (!s m)=u m := by cases a : s m <;> cases b : u m <;> simp_all
          have b : f (mark s m (!s m))=f (mark u m (!s m)) :=
            sc _ _ (mark_eq (same_flip eq))
          rw [ne,marked] at b
          rw [ne] at z
          omega
      intro j l
      change j<m+1 at l
      by_cases x : j=m
      · subst j;exact atM
      · exact eq j (by change j<m;omega)
    · intro single
      have z0 : f (mark s m (!s m))=0 := by
        apply Nat.eq_zero_of_not_pos
        intro h
        have e : mark s m (!s m) m=s m := single _ h m (Nat.lt_succ_self _)
        simp [mark] at e
      have q : splitPay m (pair m f)=pair m f s := by
        apply sole.mpr
        intro u pos
        change 0<pair m f u at pos
        rw [pair_eq] at pos
        by_cases b : 0<f u
        · exact begin_eq (single _ b)
        · have a := single (mark u m (!u m)) (show 0<f (mark u m (!u m)) by omega)
          intro j l
          have y : j<m := l
          simpa [eqB,mark,Nat.ne_of_lt y] using (begin_eq a j l)
      change splitPay (m+1) f=f s
      omega

private def expense (n m : Nat) (d : Menu) (s : Mark) (x : Nat) (b : Bool) : Pay :=
  fun h => Weight m h * Payment n m d s x b h

private theorem expense_scope (n m : Nat) (d : Menu) (s : Mark) (x : Nat) (b : Bool) :
    Scope m (expense n m d s x b) := by
  intro h u eq
  unfold expense Weight eqN
  rw [show size m h=size m u from by
        have aux : ∀v,v≤m → size v h=size v u := by
          intro v
          induction v with
          | zero => intro _;rfl
          | succ v ih =>
            intro l
            rw [size,size,ih (by omega),eq v l]
        exact aux _ (Nat.le_refl _),
      pay_scope n m d s x b h u eq]

private theorem weight_pos (m : Nat) (u : Mark) : 0<Weight m u :=
  Nat.mul_pos (OmissionClock.positive_law _ _ _) (OmissionClock.positive_law _ _ _)

private theorem weight_sym (m : Nat) (u : Mark) : Weight m (Opposite u)=Weight m u := by
  have h : ∀l,size l (Opposite u)+size l u=l := by
    intro l
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [size,size]
      cases e : u l <;> simp [Opposite,notB,e] <;> omega
  have a := h m
  unfold Weight times minus
  rw [show m-size m (Opposite u)=size m u by omega,show m-size m u=size m (Opposite u) by omega,
    Nat.mul_comm]

private theorem opp (s : Mark) : Opposite (Opposite s)=s := by
  funext i;simp [Opposite,notB]

private theorem charge {n m d s x b u} (y : Flips n m d s x b u=true) :
    expense n m d s x b (Opposite u)=Weight m u := by
  unfold expense Payment PayIf
  rw [opp,y,weight_sym]
  simp [choose,one]

private theorem exposed {n m d s x b e} (y : 0<expense n m d s x b e) :
    Flips n m d s x b (Opposite e)=true := by
  cases q : Flips n m d s x b (Opposite e) with
  | true => rfl
  | false => simp [expense,Payment,PayIf,q,choose,zero] at y

private theorem prices {n m d s x b} (edit : ValidEdit n m d s x b) :
    Weight m (Base s x b)≤Cost n m d s x b ∧
    (Cost n m d s x b=Weight m (Base s x b) ↔
      ∀u:Mark,Flips n m d s x b u=true → EqualOn m u (Base s x b)) := by
  let a := Base s x b
  have count : expense n m d s x b (Opposite a)=Weight m a :=
    charge (base_law _ _ _ _ _ _ edit)
  obtain ⟨lo,exactAt⟩ := point_law m _ (Opposite a) (expense_scope n m d s x b)
  refine ⟨?_,?_,?_⟩
  · exact Nat.le_trans (Nat.le_of_eq count.symm) lo
  · intro e u on
    have l : 0<expense n m d s x b (Opposite u) := by rw [charge on];exact weight_pos m u
    have eq := op_m (exactAt.mp (Eq.trans e count.symm) _ l)
    rw [opp,opp] at eq
    exact eq
  · intro all
    refine Eq.trans (exactAt.mpr ?_) count
    intro u l
    have eq := op_m (all _ (exposed l))
    rw [opp] at eq
    exact eq

theorem floor_law : FloorLaw := by
  intro n m d s x b valid
  exact (prices valid).1

private theorem larger (u : Mark) (j i : Nat) :
    Enlarge u j i=true ↔ i=j ∨ u i=true := by
  simp [Enlarge,orB,sameN]

theorem neighbors_law : NeighborsLaw := by
  intro n m d s x b valid
  let a := Base s x b
  constructor
  · intro equal j h no
    change Flips n m d s x b (Enlarge a j)=false
    cases y : Flips n m d s x b (Enlarge a j) with
    | false => rfl
    | true =>
      have eq := (prices valid).2.mp equal _ y j h
      have p := (larger a j j).mpr (Or.inl rfl)
      exact Bool.noConfusion (Eq.trans p.symm (Eq.trans eq no))
  · intro no
    apply (prices valid).2.mpr
    intro u on
    have sub := ((flip_test _ _ _ _ _ _ _).mp on).1
    refine same ?_ sub
    intro j l y
    change a j=true
    cases z : a j with
    | true => rfl
    | false =>
      have low : EveryQuote.Sub m a (Enlarge a j) :=
        fun _ _ p => (larger _ _ _).mpr (Or.inr p)
      have hi : EveryQuote.Sub m (Enlarge a j) u := by
        intro i li w
        rcases (larger _ _ _).mp w with e|p
        · subst i;exact y
        · exact sub _ li p
      have more := interval_law n m d s x b u (Enlarge a j) low hi on
      exact Bool.noConfusion (Eq.trans (Eq.symm (no j l z)) more)

theorem positive_law : PositiveLaw := by
  intro n m d s x b valid
  exact Nat.lt_of_lt_of_le (weight_pos m _) (floor_law n m d s x b valid)

theorem partition_law : PartitionLaw := by
  intro n m d s small apart covers
  have valid : ValidEdit n m d s 0 false := ⟨small,fun e => Bool.noConfusion e⟩
  apply (neighbors_law _ _ _ _ _ _ valid).mpr
  intro j l hole
  change s j=false at hole
  obtain ⟨a,ha,hit⟩ := covers j l
  obtain ⟨x,lx,belongs,yes⟩ := small.1 a ha
  have ne : x≠j := by
    intro e;subst x;exact Bool.noConfusion (Eq.trans hole.symm yes)
  change Flips n m d s 0 false (Enlarge s j)=false
  cases e : Flips n m d s 0 false (Enlarge s j) with
  | false => rfl
  | true =>
    have need := (cut_test _ _ _ _ _).mp ((flip_test _ _ _ _ _ _ _).mp e).2
    apply False.elim;apply need _ lx yes
    intro b hb
    obtain ⟨y,ly,py,vy⟩ := small.1 b hb
    by_cases eq : x=y
    · subst y
      have ab : a=b := apart a b x ha hb lx belongs py
      subst b
      exact ⟨j,l,hit,(erase_on _ _ _).mpr ⟨(larger _ _ _).mpr (Or.inl rfl),ne⟩⟩
    · exact ⟨y,ly,py,(erase_on _ _ _).mpr ⟨(larger _ _ _).mpr (Or.inr vy),eq⟩⟩

theorem blue_law : BlueLaw := by
  unfold BlueLaw both eqN
  decide +kernel

theorem gold_law : GoldLaw := by
  unfold GoldLaw both eqN
  decide +kernel

private theorem crucial {n m d u j} :
    Critical n m d u j=true ↔ u j=true ∧ ¬Meets n m d (Erase u j) := by
  unfold Critical andB
  rw [Bool.and_eq_true,negate]
  exact and_congr_right (fun _ => not_congr (miss_law _ _ _ _))

theorem critical_law : CriticalLaw := by
  intro n m d s u small
  have cond : Flips n m d s 0 false u=true ↔ EveryQuote.Sub m s u ∧ Needed n m d s u :=
    Iff.trans (flip_test _ _ _ _ _ _ _) (and_congr_right (fun _ => cut_test _ _ _ _ _))
  constructor
  · intro y
    obtain ⟨incl,need⟩ := cond.mp y
    apply same
    · intro j l hit
      have no := (crucial.mp hit).2
      change s j=true
      cases e : s j with
      | true => rfl
      | false => exact False.elim (no (monotone (include_erased incl e) small.1))
    · exact fun j l on => crucial.mpr ⟨incl j l on,need j l on⟩
  · intro e
    apply cond.mpr
    have info := fun j l on => crucial.mp (equal_hits (same_flip e) j l on)
    exact ⟨fun j l on => (info j l on).1,fun j l on => (info j l on).2⟩

theorem core_law : CoreLaw := by
  intro n m d u
  constructor
  · intro hit
    apply (Overcount.delete_law _ _ _ _).mpr
    refine ⟨hit,?_⟩
    intro j _ on survive
    have incl : EveryQuote.Sub m (Critical n m d u) u := fun _ _ yes => (crucial.mp yes).1
    exact (crucial.mp on).2 (monotone (lift_erase incl) survive)
  · exact fun core => core.1

end EditPrice
