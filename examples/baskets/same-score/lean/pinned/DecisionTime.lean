import EveryQuote

/-! Decision time. A witness must work when its quote is considered. -/
namespace DecisionTime
open RunNames LineItems EveryQuote

def anyIndex : Nat → Mark → Bool
  | 0, _ => false
  | n+1, p => anyIndex n p || p n

def ticks (step : Nat → Mark → Mark) : Nat → Mark
  | 0 => fun _ => true
  | n+1 => step n (ticks step n)

def minus (a b : Nat) := a-b
def bitIf (b yes no : Bool) := if b then yes else no

def Order : Nat → View → Prop :=
fun m r => both (Fits m m r) (Separate m r)

def Accept : Nat → Menu → Nat → Mark → Prop :=
fun t d i a => EveryQuote.Sub t a (Support d i)

def Reads : Nat → Menu → Nat → Mark → Bool :=
fun t d i a => notB (anyIndex t (fun x => andB (a x) (d i x)))

def Other : Nat → Nat → Menu → Mark → Nat → Mark → Bool :=
fun t m d s i a => anyIndex m (fun j =>
  andB (s j) (andB (notB (sameN i j)) (Reads t d j a)))

def Lock : Nat → Nat → Nat → Menu → Mark → Nat → Bool :=
fun t k m d s i => anyIndex (Ways t k) (fun b =>
  notB (Other t m d s i (Trim t k d i b)))

def Step : Nat → Nat → Nat → Menu → View → Nat → Mark → Mark :=
fun t k m d r q s i => bitIf (sameN (r i) q) (Lock t k m d s i) (s i)

def Trace : Nat → Nat → Nat → Menu → View → Nat → Mark :=
fun t k m d r => ticks (Step t k m d r)

def Ends : Nat → Nat → Nat → Menu → View → Mark → Prop :=
fun t k m d r f => allN (fun i => implies (ltN i m)
  (eqB (Trace t k m d r m i) (f i)))

def Covers : Nat → Nat → Nat → Menu → Mark → Prop :=
fun t k m d f => eachMark (fun a => implies (leN (size t a) k)
  (implies (HitList t m d a) (someN (fun j =>
    both (ltN j m) (both (eqB (f j) lit) (Accept t d j a))))))

def Alone : Nat → Nat → Nat → Menu → Mark → Nat → Mark → Prop :=
fun t k m d s i a => both (leN (size t a) k) (both (Accept t d i a)
  (allN (fun j => implies (ltN j m) (implies (neN i j)
    (implies (Accept t d j a) (eqB (s j) off))))))

def Timely : Nat → Nat → Nat → Menu → View → Mark → Nat → Mark → Prop :=
fun t k m d r f i a => both (Alone t k m d f i a)
  (allN (fun j => implies (ltN j m) (implies (neN i j)
    (implies (Accept t d j a) (ltN (r j) (r i))))))

def Receipt : Nat → Nat → Nat → Menu → View → Mark → Prop :=
fun t k m d r f => both (Covers t k m d f)
  (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
    (someRead (fun a => Timely t k m d r f i a)))))

def FinalOnly : Nat → Nat → Nat → Menu → Mark → Prop :=
fun t k m d f => both (Covers t k m d f)
  (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
    (someRead (fun a => Alone t k m d f i a)))))

def Relax : Nat → View → View → Mark → Prop :=
fun m r u f => allN (fun i => allN (fun j =>
  implies (ltN i m) (implies (ltN j m) (implies (eqB (f i) lit)
    (implies (eqB (f j) off) (implies (ltN (r j) (r i)) (ltN (u j) (u i))))))))

def Sweep : Nat → Mark → View :=
fun m f i => choose (f i) (minus m (successor (size i f)))
  (minus i (size i f))

def Compact : Nat → Nat → Nat → Menu → View → Mark → Prop :=
fun t k m d r f => both (Covers t k m d f)
  (allN (fun i => implies (ltN i m) (implies (eqB (f i) lit)
    (someN (fun b => both (ltN b (Ways t k)) (Timely t k m d r f i (Trim t k d i b)))))))

def TwoRows : Menu :=
fun i x => andB (sameN i one) (sameN x one)

def FirstOnly : Mark :=
fun i => sameN i zero

def Cut : Mark :=
fun x => sameN x one

def Forward : View :=
fun i => i

def Backward : View :=
fun i => minus one i

def ReadLaw : Prop :=
allN (fun t => allMenu (fun d => allN (fun i => eachMark (fun a =>
  iffP (eqB (Reads t d i a) lit) (Accept t d i a)))))

def LockLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  allN (fun i =>
  iffP (eqB (Lock t k m d s i) lit)
    (someRead (fun a => Alone t k m d s i a))))))))

def ReplacementLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  allN (fun i => eachMark (fun a =>
  implies (eqB (Lock t k m d s i) off) (implies (leN (size t a) k)
    (implies (Accept t d i a) (someN (fun j => both (ltN j m)
      (both (neN i j) (both (eqB (s j) lit) (Accept t d j a))))))))))))))

def PendingLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  allN (fun q => allN (fun i =>
  implies (leN q (r i)) (eqB (Trace t k m d r q i) lit))))))))

def FixedLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  allN (fun q => allN (fun i =>
  implies (ltN (r i) q)
    (eqB (Trace t k m d r q i) (Lock t k m d (Trace t k m d r (r i)) i)))))))))

def StageLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  eachMark (fun f => allN (fun q => allN (fun i =>
  implies (Ends t k m d r f) (implies (ltN i m)
    (implies (leN q m) (iffP (eqB (Trace t k m d r q i) off)
      (both (eqB (f i) off) (ltN (r i) q)))))))))))))

def CarryLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  allN (fun q =>
  implies (Separate m r) (Covers t k m d (Trace t k m d r q))))))))

def ReceiptLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  eachMark (fun f =>
  implies (Order m r) (iffP (Ends t k m d r f) (Receipt t k m d r f))))))))

def UniqueLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  eachMark (fun f => eachMark (fun s =>
  implies (Order m r) (implies (Receipt t k m d r f)
    (implies (Receipt t k m d r s)
      (allN (fun i => implies (ltN i m) (eqB (f i) (s i)))))))))))))

def RelaxLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  eachMark (fun f => allMap (fun u =>
  implies (Order m r) (implies (Order m u) (implies (Relax m r u f)
    (implies (Ends t k m d r f) (Ends t k m d u f)))))))))))

def SweepLaw : Prop :=
allN (fun m => eachMark (fun f =>
  both (Order m (Sweep m f))
    (allMap (fun r => Relax m r (Sweep m f) f))))

def ReachLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  iffP (FinalOnly t k m d f)
    (someMap (fun r => both (Order m r) (Ends t k m d r f))))))))

def CanonicalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun f =>
  iffP (FinalOnly t k m d f) (Ends t k m d (Sweep m f) f))))))

def TieLaw : Prop :=
both (Fits two two (fun _ => zero))
  (deny (Covers zero zero two Generalist
    (Trace zero zero two Generalist (fun _ => zero) two)))

def CompactLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => allMap (fun r =>
  eachMark (fun f =>
  iffP (Receipt t k m d r f) (Compact t k m d r f)))))))

def PlateLaw : Prop :=
both (Ends two one two TwoRows Forward FirstOnly)
  (both (Ends two one two TwoRows Backward FirstOnly)
    (both (Alone two one two TwoRows FirstOnly zero FirstOnly)
      (both (deny (Timely two one two TwoRows Forward FirstOnly zero FirstOnly))
        (both (Timely two one two TwoRows Forward FirstOnly zero Cut)
          (Timely two one two TwoRows Backward FirstOnly zero FirstOnly)))))

private theorem any_ok (n : Nat) (p : Mark) :
    anyIndex n p=true ↔ ∃ j, j<n ∧ p j=true := by
  induction n with
  | zero => simp [anyIndex]
  | succ n ih =>
    rw [anyIndex,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,l,h⟩|h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,l,h⟩
      by_cases e : i=n
      · subst i;exact Or.inr h
      · exact Or.inl ⟨i,by omega,h⟩

private theorem not_exists (n : Nat) (p : Mark) :
    anyIndex n p=false ↔ ∀ i,i<n → p i=false := by
  constructor
  · intro no i hi
    cases h : p i with
    | false => rfl
    | true => exact Bool.noConfusion (Eq.trans no.symm ((any_ok n p).mpr ⟨i,hi,h⟩))
  · intro fail
    cases h : anyIndex n p with
    | false => rfl
    | true =>
      obtain ⟨i,l,r⟩ := (any_ok _ _).mp h
      exact Bool.noConfusion (Eq.trans (fail i l).symm r)

theorem read_law : ReadLaw := by
  intro t d i a
  simp only [eqB,Reads,notB,lit,Bool.not_eq_true',not_exists]
  constructor
  · intro ok x l h
    have y := ok x l
    have u : a x=true := h
    simp [andB,u] at y
    simp [eqB,Support,notB,lit,y]
  · intro ok x l
    cases z : a x with
    | false => rfl
    | true =>
      have v := ok x l z
      simp [eqB,lit,Support,notB] at v
      simp [andB,v]

private theorem alternative (t m : Nat) (d : Menu) (s : Mark) (i : Nat) (a : Mark) :
    Other t m d s i a=true ↔ ∃ j,j<m ∧ i≠j ∧ s j=true ∧ Accept t d j a := by
  unfold Other
  rw [any_ok]
  simp only [andB,notB,sameN,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨j,hj,v,ne,u⟩
    exact ⟨j,hj,ne,v,(read_law _ _ _ _).mp u⟩
  · rintro ⟨j,hj,ne,v,u⟩
    exact ⟨j,hj,v,ne,(read_law _ _ _ _).mpr u⟩

private theorem fitting {t k : Nat} {a : Mark} (d : Menu) (i : Nat)
    (l : size t a ≤ k) (ok : Accept t d i a) :
    ∃b, b<Ways t k ∧ EveryQuote.Sub t a (Trim t k d i b) := by
  obtain ⟨b,v,u⟩ := spread_law t k a l
  exact ⟨b,v,fun x hx h => (Bool.and_eq_true _ _).mpr ⟨u x hx h,ok x hx h⟩⟩

private theorem extends_test {t : Nat} {a b : Mark} {d : Menu} {i : Nat}
    (u : EveryQuote.Sub t a b) (p : Accept t d i b) : Accept t d i a :=
  fun x l h => p _ l (u x l h)

private theorem monotone {t : Nat} {a b : Mark}
    (s : EveryQuote.Sub t a b) : size t a ≤ size t b := by
  induction t with
  | zero => simp [size]
  | succ t ih =>
    have l := ih (fun x h => s x (Nat.lt_succ_of_lt h))
    have r : a t = true → b t = true := s t (Nat.lt_succ_self t)
    cases u : a t <;> cases v : b t <;> simp [size,u,v] <;> first | omega | simp [u,v] at r

theorem lock_law : LockLaw := by
  intro t k m d s i
  simp only [eqB,lit,Lock,any_ok,notB,Bool.not_eq_true']
  constructor
  · rintro ⟨b,hb,alt⟩
    refine ⟨Trim t k d i b,?_,fun _ _ h => ((Bool.and_eq_true _ _).mp h).2,?_⟩
    · have sub : EveryQuote.Sub t (Trim t k d i b) (card t k b) :=
        fun _ _ h => ((Bool.and_eq_true _ _).mp h).1
      have price : size t (card t k b)=min t k := size_law t k b hb
      exact Nat.le_trans (monotone sub) (by omega)
    · intro j hj ne pass
      change s j=false
      cases e : s j with
      | false => rfl
      | true =>
        have u := (alternative _ _ _ _ i _).mpr ⟨j,hj,ne,e,pass⟩
        exact Bool.noConfusion (Eq.trans alt.symm u)
  · rintro ⟨a,l,p,only⟩
    obtain ⟨b,hb,sub⟩ := fitting d i l p
    refine ⟨b,hb,?_⟩
    cases e : Other t m d s i (Trim t k d i b) with
    | false => rfl
    | true =>
      obtain ⟨j,hj,ne,v,u⟩ := (alternative _ _ _ _ _ _).mp e
      have no : s j=false := only j hj ne (extends_test sub u)
      exact Bool.noConfusion (Eq.trans no.symm v)

theorem replacement_law : ReplacementLaw := by
  intro t k m d s i a no l p
  obtain ⟨b,hb,sub⟩ := fitting d i l p
  have miss := (not_exists _ _).mp no b hb
  have v : Other t m d s i (Trim t k d i b)=true := by simpa [notB] using miss
  obtain ⟨j,hj,ne,r,u⟩ := (alternative _ _ _ _ _ _).mp v
  exact ⟨j,hj,ne,r,extends_test sub u⟩

private theorem stay {r : View} {i q : Nat} (t k m : Nat) (d : Menu) (diff : r i≠q) :
    Trace t k m d r (q+1) i=Trace t k m d r q i := by
  simp [Trace,ticks,Step,sameN,bitIf,diff]

private theorem now (t k m : Nat) (d : Menu) (r : View) (i : Nat) :
    Trace t k m d r (r i+1) i=Lock t k m d (Trace t k m d r (r i)) i := by
  simp [Trace,ticks,Step,sameN,bitIf]

theorem pending_law : PendingLaw := by
  intro t k m d r q i h
  change q≤r i at h
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [stay t k m d (show r i≠q by omega)]
    exact ih (by omega)

theorem fixed_law : FixedLaw := by
  intro t k m d r q i h
  change r i<q at h
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases e : r i=q
    · subst q;exact now t k m d r i
    · rw [stay t k m d e];exact ih (by omega)

theorem stage_law : StageLaw := by
  intro t k m d r f q i endAt hi l
  have v : Trace t k m d r m i=f i := endAt _ hi
  change q≤m at l
  change Trace t k m d r q i=false ↔ f i=false ∧ r i<q
  by_cases h : r i<q
  · have u : Trace t k m d r q i=Trace t k m d r m i :=
      Eq.trans (fixed_law _ _ _ _ _ _ _ h)
        (Eq.symm (fixed_law _ _ _ _ _ _ _ (show r i<m by omega)))
    rw [u,v];simp [h]
  · have u : Trace t k m d r q i=true := pending_law _ _ _ _ _ _ _ (Nat.le_of_not_gt h)
    simp [h,u]

theorem carry_law : CarryLaw := by
  intro t k m d r q one
  induction q with
  | zero =>
    rintro a _ ⟨i,hi,p⟩
    exact ⟨i,hi,rfl,p⟩
  | succ q ih =>
    intro a small yes
    obtain ⟨i,hi,h,p⟩ := ih a small yes
    by_cases e : r i=q
    · subst q
      cases u : Lock t k m d (Trace t k m d r (r i)) i with
      | true => exact ⟨i,hi,Eq.trans (now _ _ _ _ _ _) u,p⟩
      | false =>
        obtain ⟨j,hj,diff,v,b⟩ := replacement_law _ _ _ _ _ _ _ u small p
        have ne : r j≠r i := fun eq => diff (one _ _ hi hj eq.symm)
        exact ⟨j,hj,Eq.trans (stay t k m d ne) v,b⟩
    · exact ⟨i,hi,Eq.trans (stay t k m d e) h,p⟩

private theorem necessity {t k m : Nat} {d : Menu} {r : View} {f : Mark}
    (ord : Order m r) (out : Ends t k m d r f) : Receipt t k m d r f := by
  constructor
  · intro a l h
    obtain ⟨i,u,p,b⟩ := carry_law t k m d r m ord.2 a l h
    exact ⟨i,u,Eq.trans (Eq.symm (out i u)) p,b⟩
  · intro i hi retain
    have li : r i<m := ord.1 i hi
    have act : Lock t k m d (Trace t k m d r (r i)) i=true :=
      Eq.trans (Eq.symm (fixed_law t k m d r m i li)) (Eq.trans (out i hi) retain)
    obtain ⟨a,l,ok,unique⟩ := (lock_law _ _ _ _ _ _).mp act
    have when' := fun j hj ne u =>
      (stage_law t k m d r f (r i) j out hj (Nat.le_of_lt li)).mp (unique j hj ne u)
    exact ⟨a,⟨l,ok,fun j hj ne u => (when' j hj ne u).1⟩,fun j hj ne u => (when' j hj ne u).2⟩

private theorem prefix_agrees {t k m : Nat} {d : Menu} {r : View} {f : Mark}
    (receipt : Receipt t k m d r f) (q : Nat) :
    ∀ i,i<m → r i<q → Trace t k m d r q i=f i := by
  induction q with
  | zero => intros;omega
  | succ q ih =>
    intro i hi l
    by_cases e : r i=q
    · subst q
      rw [now]
      cases v : f i with
      | true =>
        obtain ⟨a,⟨u,ok,only⟩,when'⟩ := receipt.2 i hi v
        apply (lock_law _ _ _ _ _ _).mpr
        refine ⟨a,u,ok,?_⟩
        intro j hj ne b
        exact Eq.trans (ih j hj (when' j hj ne b)) (only j hj ne b)
      | false =>
        cases z : Lock t k m d (Trace t k m d r (r i)) i with
        | false => rfl
        | true =>
          obtain ⟨a,u,ok,only⟩ := (lock_law _ _ _ _ _ _).mp z
          obtain ⟨j,hj,ret,p⟩ := receipt.1 a u ⟨i,hi,ok⟩
          have ne : i≠j := by
            rintro rfl
            exact Bool.noConfusion (Eq.trans v.symm ret)
          have on : Trace t k m d r (r i) j=true := by
            by_cases later : r j<r i
            · exact Eq.trans (ih j hj later) ret
            · exact pending_law _ _ _ _ _ _ _ (Nat.le_of_not_gt later)
          exact Bool.noConfusion (Eq.trans on.symm (only j hj ne p))
    · rw [stay t k m d e]
      exact ih _ hi (by omega)

theorem receipt_law : ReceiptLaw := by
  intro t k m d r f ord
  exact ⟨necessity ord,fun cert i hi => prefix_agrees cert m i hi (ord.1 i hi)⟩

theorem unique_law : UniqueLaw := by
  intro t k m d r f s ord a b i hi
  exact Eq.trans (Eq.symm ((receipt_law _ _ _ _ _ _ ord).mpr a i hi))
    ((receipt_law _ _ _ _ _ _ ord).mpr b i hi)

theorem relax_law : RelaxLaw := by
  intro t k m d r f u ord other less h
  obtain ⟨cover,why⟩ := (receipt_law t k m d r f ord).mp h
  apply (receipt_law _ _ _ _ _ _ other).mpr
  refine ⟨cover,?_⟩
  intro i hi yes
  obtain ⟨a,x,y⟩ := why i hi yes
  exact ⟨a,x,fun j hj diff pass => less _ _ hi hj yes (x.2.2 j hj diff pass) (y j hj diff pass)⟩

private theorem count_bound (f : Mark) (i : Nat) : size i f≤i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [size]
    split <;> omega

private theorem interval (f : Mark) {i j : Nat} (l : i≤j) :
    size i f≤size j f ∧ size j f-size i f≤j-i := by
  induction j with
  | zero => have : i=0 := by omega
            subst i;omega
  | succ j ih =>
    by_cases e : i=j+1
    · subst i;omega
    · have h := ih (by omega)
      rw [size]
      split <;> omega

private theorem cut {m i : Nat} (f : Mark) (hi : i<m) :
    Sweep m f i<m ∧
    (f i=true → m-size m f ≤ Sweep m f i) ∧
    (f i=false → Sweep m f i < m-size m f) := by
  have p := count_bound f i
  have q := count_bound f m
  have h := interval f hi
  rw [size] at h
  cases e : f i <;> simp [Sweep,choose,minus,successor,e] at h ⊢ <;> omega

private theorem later {m i j : Nat} (f : Mark) (l : i<j) (hj : j<m) :
    Sweep m f i ≠ Sweep m f j := by
  have h := interval f l
  rw [size] at h
  have p := count_bound f i
  have q := count_bound f j
  obtain ⟨_,a,b⟩ := cut f (Nat.lt_trans l hj)
  obtain ⟨_,c,d⟩ := cut f hj
  cases u : f i <;> cases v : f j <;>
    simp [Sweep,choose,minus,successor,u,v] at h a b c d ⊢ <;> omega

theorem sweep_law : SweepLaw := by
  intro m f
  refine ⟨⟨fun i hi => (cut f hi).1,?_⟩,?_⟩
  · intro i j hi hj eq
    rcases Nat.lt_trichotomy i j with a|a|a
    · exact False.elim (later f a hj eq)
    · exact a
    · exact False.elim (later f a hi (Eq.symm eq))
  · intro r i j hi hj yes no _
    exact Nat.lt_of_lt_of_le ((cut f hj).2.2 no) ((cut f hi).2.1 yes)

theorem canonical_law : CanonicalLaw := by
  intro t k m d f
  have receipt := receipt_law t k m d (Sweep m f) f (sweep_law m f).1
  constructor
  · rintro ⟨cover,only⟩
    apply receipt.mpr
    refine ⟨cover,?_⟩
    intro i hi yes
    obtain ⟨a,p⟩ := only i hi yes
    refine ⟨a,p,?_⟩
    intro j hj ne pass
    exact Nat.lt_of_lt_of_le ((cut f hj).2.2 (p.2.2 _ hj ne pass)) ((cut f hi).2.1 yes)
  · intro endAt
    obtain ⟨cover,act⟩ := receipt.mp endAt
    refine ⟨cover,?_⟩
    intro i hi yes
    obtain ⟨a,p,_⟩ := act i hi yes
    exact ⟨a,p⟩

theorem reach_law : ReachLaw := by
  intro t k m d f
  constructor
  · intro a
    exact ⟨_,(sweep_law m f).1,(canonical_law _ _ _ _ _).mp a⟩
  · rintro ⟨r,ord,p⟩
    exact (canonical_law _ _ _ _ _).mpr
      (relax_law _ _ _ _ _ _ _ ord (sweep_law m f).1 ((sweep_law m f).2 r) p)

theorem tie_law : TieLaw := by
  refine ⟨fun _ _ => Nat.zero_lt_succ _,?_⟩
  intro ok
  obtain ⟨i,hi,yes,_⟩ := ok (fun _ => false) (Nat.le_refl 0)
    ⟨0,Nat.zero_lt_succ _,fun _ _ _ => rfl⟩
  change i<2 at hi
  have cases' : i=0 ∨ i=1 := by omega
  rcases cases' with rfl|rfl <;> exact Bool.noConfusion (show false=true from yes)

theorem compact_law : CompactLaw := by
  intro t k m d r f
  constructor
  · rintro ⟨cover,early⟩
    refine ⟨cover,?_⟩
    intro i hi kept
    obtain ⟨a,⟨l,p,u⟩,when'⟩ := early i hi kept
    obtain ⟨b,hb,sub⟩ := fitting d i l p
    have fits : size t (Trim t k d i b) ≤ k := by
      have left : EveryQuote.Sub t (Trim t k d i b) (card t k b) :=
        fun _ _ h => ((Bool.and_eq_true _ _).mp h).1
      have width : size t (card t k b)=min t k := size_law _ _ _ hb
      exact Nat.le_trans (monotone left) (by omega)
    exact ⟨b,hb,⟨fits,fun _ _ h => ((Bool.and_eq_true _ _).mp h).2,
      fun j hj ne ok => u j hj ne (extends_test sub ok)⟩,
      fun j hj ne ok => when' j hj ne (extends_test sub ok)⟩
  · rintro ⟨cover,index⟩
    refine ⟨cover,?_⟩
    intro i hi kept
    obtain ⟨b,_,h⟩ := index i hi kept
    exact ⟨_,h⟩

private theorem compete_plate : Accept two TwoRows one FirstOnly := by
  intro x hx p
  have : x=0 := of_decide_eq_true p
  subst x;rfl

private theorem other_row {j : Nat} (hj : ltN j two) (ne : neN zero j) : j=1 := by
  change j<2 at hj;change 0≠j at ne;omega

private theorem impossible_cut {j : Nat} (hj : ltN j two) (ne : neN zero j)
    (p : Accept two TwoRows j Cut) : False := by
  obtain rfl := other_row hj ne
  exact Bool.noConfusion (show false=true from p 1 (Nat.lt_succ_self 1) rfl)

theorem plate_law : PlateLaw := by
  have old : Alone two one two TwoRows FirstOnly zero FirstOnly := by
    refine ⟨Nat.le_refl 1,fun _ _ _ => rfl,?_⟩
    intro j hj ne _
    obtain rfl := other_row hj ne
    rfl
  refine ⟨?_,?_,old,?_,?_,?_⟩
  · intro i hi
    change i<2 at hi
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> rfl
  · intro i hi
    change i<2 at hi
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl|rfl <;> rfl
  · intro h
    exact Nat.not_lt_zero 1 (h.2 1 (Nat.lt_succ_self _) (by unfold neN zero;decide) compete_plate)
  · exact ⟨⟨Nat.le_refl 1,fun _ _ _ => rfl,fun _ hj ne p => False.elim (impossible_cut hj ne p)⟩,
      fun _ hj ne p => False.elim (impossible_cut hj ne p)⟩
  · refine ⟨old,?_⟩
    intro j hj ne _
    obtain rfl := other_row hj ne
    exact Nat.zero_lt_succ 0

end DecisionTime
