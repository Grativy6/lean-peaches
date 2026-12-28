import BatchChange

/-! How many rows must underlie a first joint error on a flat checklist? -/
namespace MatchRows
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore Overcount EditPrice BatchChange

def Venue : Nat → Menu → Mark :=
fun k d => Together k d AllOn

def Shared : Nat → Menu → Nat → Prop :=
fun k d x => allN (fun i => implies (ltN i k) (eqB (d i x) lit))

def Hole : Nat → Menu → Nat → Nat → Prop :=
fun k d i x => both (ltN i k) (both (eqB (Venue k d x) lit) (eqB (d i x) off))

def Cross : Nat → Menu → Nat → Nat → Prop :=
fun k d x y => someN (fun i => someN (fun j => both (neN i j)
    (both (Hole k d i x) (Hole k d j y))))

def RowToken : Nat → Nat → Menu → Nat → Nat → Prop :=
fun k m d x y => both (ltN x m) (both (ltN y m)
   (either (both (eqN x y) (Shared k d x)) (Cross k d x y)))

def PairMask : Nat → Nat → Mark :=
fun x y z => orB (sameN z x) (sameN z y)

def Slice : Nat → Menu → Mark → Mark :=
fun k d s x => andB (Venue k d x) (s x)

def ExactRow : Nat → Nat → Menu → Mark → Nat → Nat → Prop :=
fun k m d s x y => EqualOn m (Slice k d s) (PairMask x y)

def Contains : Nat → Nat → Menu → Mark → Prop :=
fun k m d s => someN (fun x => someN (fun y =>
   both (RowToken k m d x y) (both (eqB (s x) lit) (eqB (s y) lit))))

def Under : Nat → Nat → Menu → Mark → Prop :=
fun k m d u => someN (fun i => both (ltN i k) (EveryQuote.Sub m (d i) u))

def Basis : Nat → Nat → Menu → Nat → Menu → Prop :=
fun n m h q b => eachMark (fun u => iffP (Meets n m h u) (Under q m b u))

def Narrowed : Nat → Nat → Menu → Nat → Menu → Prop :=
fun n m h k d => eachMark (fun u => implies (EveryQuote.Sub m u (Venue k d))
   (iffP (Meets n m h u) (Under k m d u)))

def FullBatch : Nat → Nat → Menu → Prop :=
fun k m d => both (Irredundant k m d) (First k m d AllOn)

def CoversAll : Nat → Nat → Menu → Nat → Menu → Prop :=
fun n m h k d => allN (fun x => allN (fun y => implies (RowToken k m d x y)
    (someN (fun z => both (ltN z n) (ExactRow k m d (h z) x y)))))

def NoStrays : Nat → Nat → Menu → Nat → Menu → Prop :=
fun n m h k d => allN (fun z => implies (ltN z n) (Contains k m d (h z)))

def Selects : Nat → Nat → Mark → View → Prop :=
fun k q t w => both (Fits k q w) (both (Separate k w)
  (both (allN (fun i => implies (ltN i k) (eqB (t (w i)) lit)))
    (allN (fun j => implies (ltN j q) (implies (eqB (t j) lit)
      (someN (fun i => both (ltN i k) (eqN (w i) j))))))))

def Selected : Menu → View → Menu :=
fun b w i => b (w i)

def PairCount : Nat → Nat :=
fun k => sumN k (fun i => i)

def SerialPair : Nat → Nat → Nat :=
fun i j => addN (PairCount j) i

def Ranked : Nat → Nat → Nat → Nat → Prop :=
fun k z i j => both (ltN i j) (both (ltN j k) (eqN z (SerialPair i j)))

def OmitSelf : Nat → Menu :=
fun k i x => andB (lower x k) (AllExcept i x)

def Realizable : Nat → Nat → Nat → Prop :=
fun n m k => someMenu (fun h => someMenu (fun d => both (FullBatch k m d)
   (Narrowed n m h k d)))

def ListsAll : Nat → Nat → Menu → Nat → Menu → Prop :=
fun n m h q b => both (allN (fun i => implies (ltN i q) (Minimal n m h (b i))))
  (eachMark (fun u => implies (Minimal n m h u)
     (someN (fun i => both (ltN i q) (EqualOn m (b i) u)))))

def Roster : Nat → Nat → Menu → View → Prop :=
fun k m d w => allN (fun i => implies (ltN i k)
   (both (ltN (w i) m) (Hole k d i (w i))))

def Printed : Nat → Nat → Menu → Mark → View → Nat → Prop :=
fun k m d s w z => someN (fun i => someN (fun j => both (Ranked k z i j)
   (ExactRow k m d s (w i) (w j))))

def Register : Nat → Nat → Menu → Nat → Menu → View → View → Prop :=
fun n m h k d w r => both (Fits (PairCount k) n r)
    (both (allN (fun z => implies (ltN z (PairCount k)) (Printed k m d (h (r z)) w z)))
     (allN (fun x => allN (fun y => implies (ltN x (PairCount k))
       (implies (ltN y (PairCount k)) (implies
        (EqualOn m (Slice k d (h (r x))) (Slice k d (h (r y)))) (eqN x y)))))))

def Padded : Nat → Nat → View → View → Prop :=
fun n k w r => both (allN (fun z => implies (ltN z n)
   (both (ltN (w z) (r z)) (ltN (r z) k))))
  (allN (fun z => implies (ltN z (PairCount k)) (Ranked k z (w z) (r z))))

def PrintRows : View → View → Menu :=
fun w r z => PairMask (w z) (r z)

def Offices : Nat → Nat → Nat → Prop :=
fun n m k => someMenu (fun h => someN (fun q => someMenu (fun b =>
   someRead (fun t => someMap (fun w => both (ListsAll n m h q b)
     (both (Irredundant q m b) (both (First q m b t) (Selects k q t w))))))))

def VenueLaw : Prop :=
allN (fun k => allMenu (fun d => allN (fun x =>
  iffP (eqB (Venue k d x) lit) (someN (fun i => both (ltN i k) (eqB (d i x) lit))))))

def BasisLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun q => allMenu (fun b =>
  implies (Irredundant q m b) (iffP (Basis n m h q b) (ListsAll n m h q b)))))))

def LinkLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun q => allMenu (fun b => allN (fun k => eachMark (fun t => allMap (fun w =>
  implies (Basis n m h q b) (implies (Irredundant q m b) (implies (First q m b t)
   (implies (Selects k q t w) (both (FullBatch k m (Selected b w))
     (Narrowed n m h k (Selected b w))))))))))))))

def DisjointLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => allN (fun i => allN (fun j => allN (fun x =>
  implies (FullBatch k m d) (implies (ltN x m) (implies (Hole k d i x)
   (implies (Hole k d j x) (eqN i j))))))))))

def HoleLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => allN (fun i =>
  implies (FullBatch k m d) (implies (ltN i k) (someN (fun x => both (ltN x m) (Hole k d i x))))))))

def TokenLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  implies (FullBatch k m d)
   (iffP (Contains k m d s) (Meets k m d s))))))

def SupplyLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun k => allMenu (fun d =>
  implies (FullBatch k m d) (implies (Narrowed n m h k d) (CoversAll n m h k d)))))))

def RowsLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun k => allMenu (fun d =>
  implies (FullBatch k m d)
   (iffP (Narrowed n m h k d) (both (CoversAll n m h k d) (NoStrays n m h k d))))))))

def CountLaw : Prop :=
allN (fun k =>
  eqN (times two (PairCount k)) (times k (minus k one)))

def RangeLaw : Prop :=
allN (fun k => allN (fun i => allN (fun j =>
  implies (ltN i j) (implies (ltN j k) (ltN (SerialPair i j) (PairCount k))))))

def DecodeLaw : Prop :=
allN (fun k => allN (fun z =>
  implies (ltN z (PairCount k)) (someN (fun i => someN (fun j => Ranked k z i j)))))

def UniqueLaw : Prop :=
allN (fun k => allN (fun z => allN (fun i => allN (fun j => allN (fun x => allN (fun y =>
  implies (Ranked k z i j) (implies (Ranked k z x y) (both (eqN i x) (eqN j y)))))))))

def RosterLaw : Prop :=
allN (fun k => allN (fun m => allMenu (fun d =>
  implies (FullBatch k m d) (someMap (fun w => Roster k m d w)))))

def RegisterLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun k => allMenu (fun d => allMap (fun w =>
  implies (FullBatch k m d) (implies (CoversAll n m h k d)
    (implies (Roster k m d w) (someMap (fun r => Register n m h k d w r))))))))))

def LowerLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun k => allMenu (fun d =>
  implies (FullBatch k m d) (implies (CoversAll n m h k d) (leN (PairCount k) n)))))))

def PadLaw : Prop :=
allN (fun n => allN (fun k =>
  implies (leN two k) (implies (leN (PairCount k) n) (someMap (fun w => someMap (fun r => Padded n k w r))))))

def PrintLaw : Prop :=
allN (fun n => allN (fun m => allN (fun k => allMap (fun w => allMap (fun r =>
  implies (leN two k) (implies (leN k m) (implies (leN (PairCount k) n)
   (implies (Padded n k w r) (Basis n m (PrintRows w r) k (OmitSelf k))))))))))

def BuildLaw : Prop :=
allN (fun n => allN (fun m => allN (fun k =>
  implies (leN two k) (implies (leN k m) (implies (leN (PairCount k) n)
    (both (FullBatch k m (OmitSelf k)) (someMenu (fun h => Basis n m h k (OmitSelf k)))))))))

def BudgetLaw : Prop :=
allN (fun n => allN (fun m => allN (fun k =>
  iffP (Realizable n m k)
   (both (leN two k) (both (leN k m) (leN (PairCount k) n))))))

def SeventeenLaw : Prop :=
both (eqN (PairCount seventeen) (times seventeen (times two four)))
   (both (Realizable (PairCount seventeen) seventeen seventeen)
    (allN (fun m => deny (Realizable (minus (PairCount seventeen) one) m seventeen))))

def OfficesLaw : Prop :=
allN (fun n => allN (fun m => allN (fun k =>
  iffP (Offices n m k) (both (leN two k) (both (leN k m) (leN (PairCount k) n))))))

def BoundaryLaw : Prop :=
allN (fun n => allN (fun m =>
  iffP (Offices n m seventeen) (both (leN seventeen m) (leN (times seventeen (times two four)) n))))

def PickedLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun k => allMenu (fun d => allN (fun i =>
  implies (FullBatch k m d) (implies (Narrowed n m h k d)
   (implies (ltN i k) (Minimal n m h (d i))))))))))

def ReturnLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun h => allN (fun q => allMenu (fun b => allN (fun k => eachMark (fun t => allMap (fun w =>
  implies (ListsAll n m h q b) (implies (Irredundant q m b) (implies (Selects k q t w)
    (iffP (First q m b t)
      (both (FullBatch k m (Selected b w))
       (both (CoversAll n m h k (Selected b w)) (NoStrays n m h k (Selected b w)))))))))))))))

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

theorem venue_law : VenueLaw := by
  intro k d x
  change anyIndex k (fun i => andB true (d i x))=true ↔ ∃ i,i<k ∧ d i x=true
  rw [any_ok]
  simp only [andB,Bool.true_and]

private theorem subset_join {m u v w} (a : EveryQuote.Sub m u v) (b : EveryQuote.Sub m v w) :
    EveryQuote.Sub m u w := fun i l y => b i l (a i l y)

private theorem equal_sets {m u v} (a : EveryQuote.Sub m u v) (b : EveryQuote.Sub m v u) :
    EqualOn m u v := fun i l => Bool.eq_iff_iff.mpr ⟨a i l,b i l⟩

theorem basis_law : BasisLaw := by
  intro n m h q b irr
  constructor
  · intro p
    have hits : ∀i,i<q → Meets n m h (b i) :=
      fun i l => (p _).mpr ⟨i,l,fun _ _ x => x⟩
    constructor
    · intro i l
      refine ⟨hits i l,?_⟩
      intro v z r
      obtain ⟨j,g,s⟩ := (p v).mp z
      have eq : j=i := irr j i g l (subset_join s r)
      subst j;exact equal_sets r s
    · intro u minimal
      obtain ⟨i,l,a⟩ := (p u).mp minimal.1
      exact ⟨i,l,minimal.2 _ (hits i l) a⟩
  · rintro ⟨all,listed⟩ u
    constructor
    · intro hit
      obtain ⟨v,f,r⟩ := EditPrice.small_law _ _ _ _ hit
      obtain ⟨i,l,e⟩ := listed v f
      exact ⟨i,l,fun x g y => r x g (Eq.trans (Eq.symm (e x g)) y)⟩
    · rintro ⟨i,l,e⟩ z g
      obtain ⟨x,p,a,c⟩ := (all i l).1 z g
      exact ⟨x,p,a,e x p c⟩

private theorem range_union {k q b t w} (sel : Selects k q t w) (x : Nat) :
    Venue k (Selected b w) x=true ↔ Together q b t x=true := by
  have z : Venue k (Selected b w) x=true ↔ ∃i,i<k ∧ b (w i) x=true := venue_law _ _ _
  rw [z,Together,any_ok]
  constructor
  · rintro ⟨i,l,e⟩
    exact ⟨w i,sel.1 i l,(Bool.and_eq_true _ _).mpr ⟨sel.2.2.1 i l,e⟩⟩
  · rintro ⟨j,g,y⟩
    obtain ⟨a,e⟩ := (Bool.and_eq_true _ _).mp y
    obtain ⟨i,l,r⟩ := sel.2.2.2 _ g a
    change w i=j at r;subst j
    exact ⟨i,l,e⟩

theorem link_law : LinkLaw := by
  intro n m h q b k t w list irr joint sel
  obtain ⟨pair,pass,forced⟩ := (BatchChange.first_law _ _ _ _).mp joint
  refine ⟨⟨?_,(BatchChange.first_law _ _ _ _).mpr ⟨?_,fun _ _ _ => rfl,?_⟩⟩,?_⟩
  · intro i j l r sub
    exact sel.2.1 i j l r (irr _ _ (sel.1 i l) (sel.1 j r) sub)
  · obtain ⟨x,y,l,g,ne,a,c⟩ := pair
    obtain ⟨i,v,ex⟩ := sel.2.2.2 _ l a
    obtain ⟨j,u,ey⟩ := sel.2.2.2 _ g c
    exact ⟨i,j,v,u,fun e => ne (Eq.trans (Eq.symm ex) ((congrArg w e).trans ey)),rfl,rfl⟩
  · rintro i j ⟨l,g,ne,_⟩ x r y
    exact forced (w i) (w j) ⟨sel.1 _ l,sel.1 _ g,fun e => ne (sel.2.1 _ _ l g e),
      sel.2.2.1 _ l,sel.2.2.1 _ g⟩ x r ((range_union sel x).mp y)
  · intro u sub
    constructor
    · intro hit
      obtain ⟨j,l,r⟩ := (list u).mp hit
      have z : EveryQuote.Sub m (b j) (Together q b t) :=
        fun x g v => (range_union sel x).mp (sub x g (r x g v))
      have y := pass j l ((BatchChange.fail_law _ _ _ _).mpr z)
      obtain ⟨i,g,e⟩ := sel.2.2.2 _ l y
      change w i=j at e;subst j
      exact ⟨i,g,r⟩
    · rintro ⟨i,l,r⟩
      exact (list u).mpr ⟨w i,sel.1 _ l,r⟩

private theorem limits {k m d} (h : FullBatch k m d) : 2≤k ∧ k≤m :=
  (BatchChange.limit_law k m).mp ⟨d,h⟩

theorem disjoint_law : DisjointLaw := by
  intro k m d i j x h l a b
  by_cases e : i=j
  · exact e
  · have y : Joins d i j x=true :=
      ((BatchChange.first_law _ _ _ _).mp h.2).2.2 i j ⟨a.1,b.1,e,rfl,rfl⟩ x l a.2.1
    have z : d i x=false := a.2.2
    have u : d j x=false := b.2.2
    simp [Joins,orB,z,u] at y

private theorem missing {m : Nat} {u v : Mark} (no : ¬EveryQuote.Sub m u v) :
    ∃x,x<m ∧ u x=true ∧ v x=false := by
  cases a : anyIndex m (fun x => andB (u x) (notB (v x))) with
  | false =>
    have fits : FitsInside m u v=true := by unfold FitsInside;rw [a];rfl
    exact False.elim (no ((inside_law _ _ _).mp fits))
  | true =>
    obtain ⟨x,b,c⟩ := (any_ok _ _).mp a
    obtain ⟨yes,g⟩ := (Bool.and_eq_true _ _).mp c
    exact ⟨x,b,yes,by simpa [notB] using g⟩

private theorem included {k d i m} (l : i<k) : EveryQuote.Sub m (d i) (Venue k d) :=
  fun _ _ yes => (venue_law _ _ _).mpr ⟨i,l,yes⟩

theorem hole_law : HoleLaw := by
  intro k m d i h l
  have twoK := (limits h).1
  have other : ∃j,j<k ∧ j≠i := by
    by_cases e : i=0
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,by omega⟩
  obtain ⟨j,g,e⟩ := other
  obtain ⟨x,r,y,z⟩ := missing (m:=m) (u:=d j) (v:=d i) (fun sub => e (h.1 j i g l sub))
  exact ⟨x,r,l,(venue_law _ _ _).mpr ⟨j,g,y⟩,z⟩

private theorem classify {k d x} (on : Venue k d x=true) :
    Shared k d x ∨ ∃ i,Hole k d i x := by
  by_cases h : Shared k d x
  · exact Or.inl h
  · right
    obtain ⟨i,l,_,v⟩ := missing (m:=k) (u:=AllOn) (v:=fun j => d j x)
      (fun sub => h (fun j g => sub j g rfl))
    exact ⟨i,l,on,v⟩

private theorem token_hit {k m d x y i} (h : FullBatch k m d)
    (a : RowToken k m d x y) (l : i<k) : d i x=true ∨ d i y=true := by
  rcases a.2.2 with ⟨_,p⟩|⟨u,v,ne,q,r⟩
  · exact Or.inl (p i l)
  · cases e : d i x with
    | true => exact Or.inl rfl
    | false =>
      cases f : d i y with
      | true => exact Or.inr rfl
      | false =>
        have b : u=i := disjoint_law _ _ _ _ _ _ h a.1 q ⟨l,q.2.1,e⟩
        have c : v=i := disjoint_law _ _ _ _ _ _ h a.2.1 r ⟨l,r.2.1,f⟩
        exact False.elim (ne (b.trans c.symm))

theorem token_law : TokenLaw := by
  intro k m d s h
  constructor
  · rintro ⟨x,y,t,a,b⟩ i l
    rcases token_hit h t l with z|z
    · exact ⟨x,t.1,z,a⟩
    · exact ⟨y,t.2.1,z,b⟩
  · intro row
    have p : 0<k := Nat.lt_of_lt_of_le (by decide : 0<2) (limits h).1
    obtain ⟨x,l,a,b⟩ := row 0 p
    rcases classify (k:=k) (d:=d) (x:=x) ((venue_law _ _ _).mpr ⟨0,p,a⟩) with all|⟨i,g⟩
    · exact ⟨x,x,⟨l,l,Or.inl ⟨rfl,all⟩⟩,b,b⟩
    obtain ⟨y,r,c,e⟩ := row i g.1
    rcases classify (k:=k) (d:=d) (x:=y) ((venue_law _ _ _).mpr ⟨i,g.1,c⟩) with z|⟨j,u⟩
    · exact ⟨y,y,⟨r,r,Or.inl ⟨rfl,z⟩⟩,e,e⟩
    have ne : i≠j := by
      intro same;subst j
      exact Bool.noConfusion (Eq.trans (Eq.symm u.2.2) c : false=true)
    exact ⟨x,y,⟨l,r,Or.inr ⟨i,j,ne,g,u⟩⟩,b,e⟩

private theorem names {x y z} : PairMask x y z=true ↔ z=x ∨ z=y := by
  simp [PairMask,orB,sameN]

private theorem inside {k d s z} : Slice k d s z=true ↔ Venue k d z=true ∧ s z=true :=
  by unfold Slice andB;rw [Bool.and_eq_true]

private theorem names_live {k m d x y} (p : FullBatch k m d) (t : RowToken k m d x y) :
    Venue k d x=true ∧ Venue k d y=true := by
  rcases t.2.2 with ⟨e,f⟩|⟨i,j,_,a,b⟩
  · have l : 0<k := Nat.lt_of_lt_of_le (by decide : 0<2) (limits p).1
    have z : Venue k d x=true := (venue_law _ _ _).mpr ⟨0,l,f _ l⟩
    change x=y at e;subst y;exact ⟨z,z⟩
  · exact ⟨a.2.1,b.2.1⟩

private theorem touch {n m h k d} (b : Narrowed n m h k d) {i} (l : i<k) :
    Meets n m h (d i) := (b _ (included l)).mpr ⟨i,l,fun _ _ v => v⟩

private theorem absent {n m h u} (no : ¬Meets n m h u) :
    ∃z,z<n ∧ ∀x,x<m → h z x=true → u x=false := by
  have choose : ∃z,z<n ∧ ¬∃x,x<m ∧ h z x=true ∧ u x=true := by
    apply Classical.byContradiction
    intro a
    apply no
    intro z l
    exact Classical.byContradiction (fun e => a ⟨z,l,e⟩)
  obtain ⟨z,l,e⟩ := choose
  refine ⟨z,l,?_⟩
  intro x g v
  cases y : u x with
  | true => exact False.elim (e ⟨x,g,v,y⟩)
  | false => rfl

theorem supply_law : SupplyLaw := by
  intro n m h k d p link x y t
  let u := fun z => Venue k d z && !PairMask x y z
  have sub : EveryQuote.Sub m u (Venue k d) := fun _ _ v => ((Bool.and_eq_true _ _).mp v).1
  have no : ¬Meets n m h u := by
    intro hit
    obtain ⟨i,l,s⟩ := (link _ sub).mp hit
    rcases token_hit p t l with a|a
    · have b : u x=true := s _ t.1 a
      simp [u,PairMask,orB,sameN] at b
    · have b : u y=true := s _ t.2.1 a
      simp [u,PairMask,orB,sameN] at b
  obtain ⟨z,lost,noz⟩ := absent no
  have small : EveryQuote.Sub m (Slice k d (h z)) (PairMask x y) := by
    intro v g b
    obtain ⟨live,on⟩ := inside.mp b
    have a : u v=false := noz v g on
    simpa [u,live,eqB,lit] using a
  have bothNames : h z x=true ∧ h z y=true := by
    have tap : ∀i,i<k → (d i x=true ∧ h z x=true) ∨ (d i y=true ∧ h z y=true) := by
      intro i g
      obtain ⟨v,r,hit,sel⟩ := touch link g z lost
      rcases names.mp (small v r (inside.mpr ⟨included (d:=d) g v r sel,hit⟩)) with e|e
      · subst v;exact Or.inl ⟨sel,hit⟩
      · subst v;exact Or.inr ⟨sel,hit⟩
    rcases t.2.2 with ⟨e,_⟩|⟨i,j,_,a,b⟩
    · change x=y at e;subst y
      rcases tap 0 (Nat.lt_of_lt_of_le (by decide : 0<2) (limits p).1) with w|w <;> exact ⟨w.2,w.2⟩
    · constructor
      · rcases tap j b.1 with w|w
        · exact w.2
        · exact Bool.noConfusion (Eq.trans w.1.symm b.2.2 : true=false)
      · rcases tap i a.1 with w|w
        · exact Bool.noConfusion (Eq.trans w.1.symm a.2.2 : true=false)
        · exact w.2
  refine ⟨z,lost,equal_sets small ?_⟩
  intro v _ b
  rcases names.mp b with e|e
  · subst v;exact inside.mpr ⟨(names_live p t).1,bothNames.1⟩
  · subst v;exact inside.mpr ⟨(names_live p t).2,bothNames.2⟩

theorem rows_law : RowsLaw := by
  intro n m h k d p
  constructor
  · intro link
    refine ⟨supply_law _ _ _ _ _ p link,?_⟩
    intro z l
    apply (token_law _ _ _ _ p).mpr
    intro i g
    obtain ⟨v,r,y,e⟩ := touch link g z l
    exact ⟨v,r,e,y⟩
  · rintro ⟨all,each⟩ u sub
    constructor
    · intro meets
      apply Classical.byContradiction
      intro no
      have hit : Meets k m d (Opposite u) := by
        intro i g
        obtain ⟨v,r,a,b⟩ := missing (u:=d i) (v:=u) (m:=m) (fun s => no ⟨i,g,s⟩)
        exact ⟨v,r,a,show Opposite u v=true by simp [Opposite,b,notB]⟩
      obtain ⟨x,y,t,a,b⟩ := (token_law _ _ _ _ p).mpr hit
      obtain ⟨z,g,e⟩ := all _ _ t
      obtain ⟨v,l,yv,w⟩ := meets z g
      have on : PairMask x y v=true := Eq.trans (Eq.symm (e v l)) (inside.mpr ⟨sub _ l w,yv⟩)
      have bad : Opposite u v=true := by
        rcases names.mp on with eq|eq
        · subst v;exact a
        · subst v;exact b
      change u v=true at w
      simp [Opposite,notB,w] at bad
    · rintro ⟨i,g,s⟩ z l
      obtain ⟨x,y,t,a,b⟩ := each z l
      rcases token_hit p t g with f|f
      · exact ⟨x,t.1,a,s x t.1 f⟩
      · exact ⟨y,t.2.1,b,s y t.2.1 f⟩

private theorem step_count (n : Nat) : PairCount (n+1) = PairCount n+n := rfl

theorem count_law : CountLaw := by
  intro k
  change 2*PairCount k=k*(k-1)
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [step_count,Nat.mul_add,ih,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.add_sub_cancel,Nat.mul_succ (n+1) n]
      omega

private theorem increasing {x y : Nat} (h : x≤y) : PairCount x≤PairCount y := by
  induction y with
  | zero => have e : x=0 := by omega
            subst x; exact Nat.le_refl _
  | succ n ih =>
    by_cases e : x=n+1
    · subst x;exact Nat.le_refl _
    · have h' := ih (by omega);rw [step_count];omega

theorem range_law : RangeLaw := by
  intro k i j l g
  change i<j at l;change j<k at g
  have z := increasing g
  rw [step_count] at z
  change PairCount j+i < PairCount k
  omega

theorem decode_law : DecodeLaw := by
  intro k z
  induction k with
  | zero => exact fun h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro l
    change z<PairCount (n+1) at l
    rw [step_count] at l
    by_cases h : z<PairCount n
    · obtain ⟨i,j,a,g,v⟩ := ih h
      exact ⟨i,j,a,Nat.lt_succ_of_lt g,v⟩
    · exact ⟨z-PairCount n,n,by change z-PairCount n<n;omega,Nat.lt_succ_self _,
        by change z=PairCount n+(z-PairCount n);omega⟩

theorem unique_law : UniqueLaw := by
  rintro k z i j x y ⟨l,g,e⟩ ⟨b,t,w⟩
  change z=PairCount j+i at e;change z=PairCount y+x at w
  have eq : j=y := by
    by_cases a : j<y
    · have c : PairCount j+i<PairCount y := range_law y i j l a
      omega
    · by_cases c : y<j
      · have d : PairCount y+x<PairCount j := range_law j x y b c
        omega
      · omega
  exact ⟨by subst y;change i=x;omega,eq⟩

private theorem select_many (n : Nat) (p : Nat → Nat → Prop)
    (yes : ∀i,i<n → ∃j,p i j) : ∃f : View,∀i,i<n → p i (f i) := by
  let f := fun i => if l : i<n then Classical.choose (yes i l) else 0
  refine ⟨f,?_⟩
  intro i l;unfold f;rw [dite_eq_left l];exact Classical.choose_spec (yes i l)

theorem roster_law : RosterLaw := by
  intro k m d h
  exact select_many k (fun i x => x<m ∧ Hole k d i x) (fun i l => hole_law _ _ _ _ h l)

private theorem inject {k m d w} (p : FullBatch k m d) (labels : Roster k m d w) :
    Separate k w := by
  intro i j g l eq
  have h := (labels j l).2
  change w i=w j at eq
  rw [← eq] at h
  exact disjoint_law _ _ _ _ _ _ p (labels i g).1 (labels i g).2 h

private theorem distinct {k m d w u v x y} (p : FullBatch k m d) (labels : Roster k m d w)
    (a : Printed k m d u w x) (b : Printed k m d v w y)
    (eq : EqualOn m (Slice k d u) (Slice k d v)) : x=y := by
  obtain ⟨i,j,⟨l,g,e⟩,row⟩ := a
  obtain ⟨r,s,⟨f,h,t⟩,other⟩ := b
  have same : EqualOn m (PairMask (w i) (w j)) (PairMask (w r) (w s)) :=
    fun z zlt => Eq.trans (Eq.symm (row z zlt)) ((eq z zlt).trans (other z zlt))
  have pick : ∀c,c<k → (c=i ∨ c=j) → c=r ∨ c=s := by
    intro c cl v
    have a : PairMask (w i) (w j) (w c)=true :=
      names.mpr (v.imp (congrArg w) (congrArg w))
    rcases names.mp (Eq.trans (Eq.symm (same _ (labels _ cl).1)) a) with z|z
    · exact Or.inl (inject p labels _ _ cl (Nat.lt_trans f h) z)
    · exact Or.inr (inject p labels _ _ cl h z)
  have pi := pick i (Nat.lt_trans l g) (Or.inl rfl)
  have pj := pick j g (Or.inr rfl)
  change i<j at l;change r<s at f
  have ei : i=r := by omega
  have ej : j=s := by omega
  subst r;subst s
  exact Eq.trans e (Eq.symm t)

theorem register_law : RegisterLaw := by
  intro n m h k d w p all labels
  have witness : ∀z,z<PairCount k → ∃r,r<n ∧ Printed k m d (h r) w z := by
    intro z l
    obtain ⟨i,j,g⟩ := decode_law k z l
    have a := labels i (Nat.lt_trans g.1 g.2.1)
    have b := labels j g.2.1
    have token : RowToken k m d (w i) (w j) :=
      ⟨a.1,b.1,Or.inr ⟨i,j,Nat.ne_of_lt g.1,a.2,b.2⟩⟩
    obtain ⟨r,v,e⟩ := all _ _ token
    exact ⟨r,v,i,j,g,e⟩
  obtain ⟨r,v⟩ := select_many _ _ witness
  exact ⟨r,fun i l => (v i l).1,fun i l => (v i l).2,
    fun _ _ a b e => distinct p labels (v _ a).2 (v _ b).2 e⟩

theorem lower_law : LowerLaw := by
  intro n m h k d p all
  obtain ⟨w,lab⟩ := roster_law _ _ _ p
  obtain ⟨r,fit,_,sep⟩ := register_law _ _ _ _ _ _ p all lab
  apply (RunNames.capacity_law _ _).mp
  refine ⟨r,fit,(RunNames.label_law _ _).mpr ?_⟩
  intro i j g l eq
  change r i=r j at eq
  apply sep i j g l
  rw [eq]
  exact fun _ _ => rfl

theorem pad_law : PadLaw := by
  intro n k twoK _cap
  let valid := fun z i j => i<j ∧ j<k ∧ (z<PairCount k → Ranked k z i j)
  have existsIJ : ∀z,z<n → ∃i j,valid z i j := by
    intro z _
    by_cases g : z<PairCount k
    · obtain ⟨i,j,h⟩ := decode_law _ _ g
      exact ⟨i,j,h.1,h.2.1,fun _ => h⟩
    · exact ⟨0,1,by decide, Nat.lt_of_lt_of_le (by decide : 1<2) twoK, fun e => False.elim (g e)⟩
  obtain ⟨w,a⟩ := select_many n (fun z i => ∃j,valid z i j) existsIJ
  obtain ⟨r,b⟩ := select_many n (fun z j => valid z (w z) j) a
  exact ⟨w,r,⟨fun i l => ⟨(b _ l).1,(b _ l).2.1⟩,fun z g => (b z (Nat.lt_of_lt_of_le g _cap)).2.2 g⟩⟩

private theorem omit_iff {k i x} : OmitSelf k i x=true ↔ x<k ∧ i≠x := by
  simp [OmitSelf,lower,andB,AllExcept,notB,sameN]

private theorem has_pair {n k w r i j} (book : Padded n k w r)
    (cap : PairCount k ≤ n) (a : i<k) (b : j<k) (ne : i≠j) :
    ∃z,z<n ∧ ((w z=i ∧ r z=j) ∨ (w z=j ∧ r z=i)) := by
  have go : ∀ x y,x<y → y<k → ∃z,z<n ∧ w z=x ∧ r z=y := by
    intro x y l g
    have v : SerialPair x y<PairCount k := range_law _ _ _ l g
    exact ⟨_,Nat.lt_of_lt_of_le v cap,unique_law _ _ _ _ _ _ (book.2 _ v) ⟨l,g,rfl⟩⟩
  by_cases p : i<j
  · obtain ⟨z,v,h⟩ := go i j p b;exact ⟨z,v,Or.inl h⟩
  · obtain ⟨z,v,h⟩ := go j i (by omega) a;exact ⟨z,v,Or.inr h⟩

theorem print_law : PrintLaw := by
  intro n m k w r twoK km cap book u
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have lost : ∀i,i<k → ∃x,x<k ∧ i≠x ∧ u x=false := by
      intro i l
      obtain ⟨x,_,v,e⟩ := missing (m:=m) (u:=OmitSelf k i) (v:=u) (fun s => no ⟨i,l,s⟩)
      exact ⟨x,(omit_iff.mp v).1,(omit_iff.mp v).2,e⟩
    obtain ⟨x,g,_,ex⟩ := lost 0 (Nat.lt_of_lt_of_le (by decide : 0<2) twoK)
    obtain ⟨y,b,ne,ey⟩ := lost x g
    obtain ⟨z,v,pair⟩ := has_pair book cap g b ne
    obtain ⟨j,_,on,yes⟩ := h z v
    change u j=true at yes
    rcases names.mp on with e|e <;> rcases pair with ⟨a,c⟩|⟨a,c⟩ <;>
      simp [e,a,c,ex,ey] at yes
  · rintro ⟨i,l,s⟩ z v
    obtain ⟨a,b⟩ := book.1 z v
    have g := Nat.lt_trans a b
    by_cases e : i=w z
    · have y : i≠r z := e.symm ▸ Nat.ne_of_lt a
      have u1 := Nat.lt_of_lt_of_le b km
      exact ⟨r z,u1,names.mpr (Or.inr rfl),s _ u1 (omit_iff.mpr ⟨b,y⟩)⟩
    · have u1 := Nat.lt_of_lt_of_le g km
      exact ⟨w z,u1,names.mpr (Or.inl rfl),s _ u1 (omit_iff.mpr ⟨g,e⟩)⟩

private theorem outline {k m : Nat} (twoK : 2≤k) (km : k≤m) : FullBatch k m (OmitSelf k) := by
  refine ⟨?_,(BatchChange.first_law _ _ _ _).mpr
    ⟨⟨0,1,by change 0<k;omega,by change 1<k;omega,by change (0:Nat)≠1;decide,rfl,rfl⟩,
     fun _ _ _ => rfl,?_⟩⟩
  · intro i j _ g sub
    by_cases e : i=j
    · exact e
    · exact False.elim ((omit_iff.mp (sub _ (Nat.lt_of_lt_of_le g km) (omit_iff.mpr ⟨g,e⟩))).2 rfl)
  · intro i j pair x _ live
    obtain ⟨v,_,on⟩ := (venue_law _ _ _).mp live
    have a := (omit_iff.mp on).1
    by_cases e : i=x
    · exact (Bool.or_eq_true _ _).mpr (Or.inr (omit_iff.mpr ⟨a,fun g => pair.2.2.1 (e.trans g.symm)⟩))
    · exact (Bool.or_eq_true _ _).mpr (Or.inl (omit_iff.mpr ⟨a,e⟩))

theorem build_law : BuildLaw := by
  intro n m k h g l
  obtain ⟨w,r,p⟩ := pad_law n k h l
  exact ⟨outline h g,PrintRows w r,print_law _ _ _ _ _ h g l p⟩

theorem budget_law : BudgetLaw := by
  intro n m k
  constructor
  · rintro ⟨h,d,p,r⟩
    exact ⟨(limits p).1,(limits p).2,lower_law _ _ _ _ _ p (supply_law _ _ _ _ _ p r)⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨p,h,z⟩ := build_law _ _ _ a b c
    exact ⟨h,OmitSelf k,p,fun u _ => z u⟩

theorem seventeen_law : SeventeenLaw := by
  refine ⟨rfl,(budget_law _ _ _).mpr ⟨?_,?_,Nat.le_refl _⟩,?_⟩
  · exact (by decide : 2≤17)
  · exact Nat.le_refl _
  · intro m h
    have bad : 136≤135 := ((budget_law _ _ _).mp h).2.2
    omega

theorem offices_law : OfficesLaw := by
  intro n m k
  constructor
  · rintro ⟨h,q,b,t,w,rows,irr,joint,sel⟩
    have info := link_law n m h q b k t w ((basis_law _ _ _ _ _ irr).mpr rows) irr joint sel
    exact (budget_law _ _ _).mp ⟨h,Selected b w,info⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨p,h,z⟩ := build_law _ _ _ a b c
    refine ⟨h,k,OmitSelf k,AllOn,fun i => i,(basis_law _ _ _ _ _ p.1).mp z,p.1,p.2,?_⟩
    exact ⟨fun _ l => l,fun _ _ _ _ e => e,fun _ _ => rfl,fun i l _ => ⟨i,l,rfl⟩⟩

theorem boundary_law : BoundaryLaw := by
  intro n m
  exact Iff.trans (offices_law _ _ _) ⟨fun p => p.2,fun p => ⟨show 2≤17 by decide,p⟩⟩

theorem picked_law : PickedLaw := by
  intro n m h k d i frame scope l
  refine ⟨touch scope l,?_⟩
  intro u y s
  obtain ⟨j,g,e⟩ := (scope u (subset_join s (included l))).mp y
  have same : j=i := frame.1 j i g l (subset_join e s)
  subst j
  exact equal_sets s e

theorem return_law : ReturnLaw := by
  intro n m h q b k t w list irr sel
  have full := (basis_law _ _ _ _ _ irr).mpr list
  constructor
  · intro first
    obtain ⟨frame,scope⟩ := link_law _ _ _ _ _ _ _ _ full irr first sel
    exact ⟨frame,(rows_law _ _ _ _ _ frame).mp scope⟩
  · rintro ⟨frame,evidence⟩
    have scope := (rows_law _ _ _ _ _ frame).mpr evidence
    obtain ⟨pair,_,forced⟩ := (BatchChange.first_law _ _ _ _).mp frame.2
    apply (BatchChange.first_law _ _ _ _).mpr
    refine ⟨?_,?_,?_⟩
    · obtain ⟨i,j,l,g,ne,_⟩ := pair
      exact ⟨w i,w j,sel.1 _ l,sel.1 _ g,fun a => ne (sel.2.1 _ _ l g a),sel.2.2.1 _ l,sel.2.2.1 _ g⟩
    · intro j g failed
      have sub := (BatchChange.fail_law _ _ _ _).mp failed
      have yes : EveryQuote.Sub m (b j) (Venue k (Selected b w)) :=
        fun x r y => (range_union sel x).mpr (sub _ r y)
      obtain ⟨i,l,e⟩ := (scope _ yes).mp (list.1 j g).1
      have same : w i=j := irr _ _ (sel.1 _ l) g e
      subst j;exact sel.2.2.1 _ l
    · rintro x y ⟨l,g,ne,a,c⟩ z r yes
      obtain ⟨i,ix,ex⟩ := sel.2.2.2 _ l a
      obtain ⟨j,jy,ey⟩ := sel.2.2.2 _ g c
      change w i=x at ex;change w j=y at ey;subst x;subst y
      exact forced i j ⟨ix,jy,fun e => ne (congrArg w e),rfl,rfl⟩ z r ((range_union sel z).mpr yes)

end MatchRows
