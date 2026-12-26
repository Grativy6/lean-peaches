import RuleBook
import SameScore

/-! What does a product of rival counts actually count?
    A selection is an ordered tuple. An indispensable line is a minimal set. -/
namespace Overcount
open RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore

def Meets : Nat → Nat → Menu → Mark → Prop :=
fun n m d s => allN (fun i => implies (ltN i n)
   (someN (fun j => both (ltN j m) (both (eqB (d i j) lit) (eqB (s j) lit)))))

def Minimal : Nat → Nat → Menu → Family :=
fun n m d s => both (Meets n m d s)
   (eachMark (fun u => implies (Meets n m d u) (implies (EveryQuote.Sub m u s) (EqualOn m u s))))

def Names : Nat → View → Mark :=
fun n w j => anyIndex n (fun i => sameN (w i) j)

def Narrow : Menu → Mark → Menu :=
fun d s i j => andB (d i j) (s j)

def Produces : Nat → Nat → Menu → Mark → View → Prop :=
fun n m d s w => both (Choices n m d w) (EqualOn m (Names n w) s)

def Replica : Nat → Nat → Menu → Mark → Nat → Prop :=
fun n m d s q =>
  both (allN (fun z => implies (ltN z q)
    (someMap (fun w => both (Produces n m d s w)
      (eqN (Serial n m (Narrow d s) w) z)))))
   (allMap (fun w => implies (Produces n m d s w)
     (both (ltN (Serial n m (Narrow d s) w) q)
       (allMap (fun v => implies (Produces n m d s v)
         (iffP (eqN (Serial n m (Narrow d s) w) (Serial n m (Narrow d s) v))
           (allN (fun i => implies (ltN i n) (eqN (w i) (v i))))))))))

def NamesAt : Nat → Nat → Menu → Labeling :=
fun n m d z s => someMap (fun w =>
   both (Produces n m d s w) (eqN (Serial n m d w) z))

def ProductExact : Nat → Nat → Menu → Prop :=
fun n m d => allN (fun q => iffP (Lists m q (Minimal n m d)) (leN (Volume n m d) q))

def Saves : Nat → Nat → Menu → Prop :=
fun n m d => someN (fun q => both (ltN q (Volume n m d)) (Lists m q (Minimal n m d)))

def Fork : Nat → Nat → Menu → Nat → Nat → Nat → Nat → Prop :=
fun n m d i j x y => both (ltN i n) (both (ltN j n) (both (neN i j)
   (both (ltN x m) (both (ltN y m) (both (neN x y)
     (both (eqB (d i x) lit) (both (eqB (d j x) lit) (eqB (d i y) lit))))))))

def Crossing : Nat → Nat → Menu → Prop :=
fun n m d => someN (fun i => someN (fun j =>
   someN (fun x => someN (fun y => Fork n m d i j x y))))

def SetAt : View → Nat → Nat → View :=
fun w i x j => choose (sameN i j) x (w j)

def Redundant : Nat → Nat → Menu → View → View → Prop :=
fun n m d w v => both (Choices n m d w) (both (Choices n m d v)
   (both (neN (Serial n m d w) (Serial n m d v))
      (EveryQuote.Sub m (Names n v) (Names n w))))

def Clean : Nat → Nat → Menu → Prop :=
fun n m d => allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n)
      (implies (EveryQuote.Sub m (d i) (d j)) (eqN i j)))))

def NoSharing : Nat → Nat → Menu → Prop :=
fun n m d => allN (fun i => allN (fun j => allN (fun x =>
   implies (ltN i n) (implies (ltN j n) (implies (ltN x m)
    (implies (eqB (d i x) lit) (implies (eqB (d j x) lit) (eqN i j))))))))

def AsQuote : Mark → Mark :=
fun s j => andB (notB (sameN j zero)) (s (minus j one))

def NoCandidate : Nat → Nat → Menu → Prop :=
fun n m d => someN (fun i => both (ltN i n)
   (allN (fun j => implies (ltN j m) (eqB (d i j) off))))

def NameLaw : Prop :=
allN (fun n => allMap (fun w => allN (fun x =>
  iffP (eqB (Names n w x) lit)
    (someN (fun i => both (ltN i n) (eqN (w i) x))))))

def DeleteLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s =>
  iffP (Minimal n m d s)
   (both (Meets n m d s) (allN (fun j => implies (ltN j m)
     (implies (eqB (s j) lit) (deny (Meets n m d (Erase s j)))))))))))

def CoverLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s =>
  iffP (Meets n m d s) (someMap (fun w => Choices n m (Narrow d s) w))))))

def EmptyLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  iffP (eqN (Volume n m d) zero) (NoCandidate n m d))))

def UnionLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w =>
  implies (Choices n m d w) (Meets n m d (Names n w))))))

def FibreLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s => allMap (fun w =>
  implies (Minimal n m d s)
    (iffP (Produces n m d s w) (Choices n m (Narrow d s) w)))))))

def MultiplicityLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s =>
  implies (Minimal n m d s) (Replica n m d s (Volume n m (Narrow d s)))))))

def RangeLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => eachMark (fun s =>
  implies (Minimal n m d s)
    (someN (fun z => both (ltN z (Volume n m d)) (NamesAt n m d z s)))))))

def BoundLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  Lists m (Volume n m d) (Minimal n m d))))

def BuildLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allN (fun i => allN (fun j => allN (fun x => allN (fun y => allMap (fun w =>
  implies (Fork n m d i j x y) (implies (Choices n m d w)
   (Redundant n m d (SetAt (SetAt w j x) i y) (SetAt (SetAt w j x) i x)))))))))))

def ReadLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w => allMap (fun v =>
  implies (Redundant n m d w v) (Crossing n m d))))))

def DetectLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  iffP (someMap (fun w => someMap (fun v => Redundant n m d w v)))
    (both (ltN zero (Volume n m d)) (Crossing n m d)))))

def TwoLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w => allMap (fun v =>
  implies (Redundant n m d w v)
    (either (EqualOn m (Names n v) (Names n w)) (deny (Minimal n m d (Names n w)))))))))

def ShortLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d => allMap (fun w => allMap (fun v =>
  implies (Redundant n m d w v)
    (Lists m (minus (Volume n m d) one) (Minimal n m d)))))))

def IndexLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  implies (deny (Crossing n m d))
    (Indexed m (Volume n m d) (Minimal n m d) (NamesAt n m d)))))

def ExactLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  iffP (ProductExact n m d) (either (NoCandidate n m d) (deny (Crossing n m d))))))

def SaveLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  iffP (Saves n m d) (someMap (fun w => someMap (fun v => Redundant n m d w v))))))

def ReducedLaw : Prop :=
allN (fun n => allN (fun m => allMenu (fun d =>
  implies (Clean n m d) (iffP (ProductExact n m d) (NoSharing n m d)))))

def ReviewLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  iffP (Required t k (successor m) (Bill d) FirstOnly zero (AsQuote s))
    (Meets (Ways t k) m (Rivals t k d) s))))))

def MinimalLaw : Prop :=
allN (fun t => allN (fun k => allN (fun m => allMenu (fun d => eachMark (fun s =>
  iffP (PrimeGroup t k (successor m) (Bill d) FirstOnly zero (AsQuote s))
    (Minimal (Ways t k) m (Rivals t k d) s))))))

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

theorem name_law : NameLaw := by
  intro n w x
  constructor
  · intro on
    obtain ⟨i,l,e⟩ := (any_ok _ _).mp on
    exact ⟨i,l,show w i=x from of_decide_eq_true e⟩
  · rintro ⟨i,l,eq⟩
    exact (any_ok _ _).mpr ⟨i,l,decide_eq_true (show w i=x from eq)⟩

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

theorem delete_law : DeleteLaw := by
  intro n m d s
  constructor
  · rintro ⟨hit,small⟩
    refine ⟨hit,?_⟩
    intro j l on left
    have sub : EveryQuote.Sub m (Erase s j) s := fun i _ y => ((erase_on _ _ _).mp y).1
    have e : Erase s j j=true := Eq.trans (small _ left sub j l) on
    exact ((erase_on _ _ _).mp e).2 rfl
  · rintro ⟨hit,every⟩
    refine ⟨hit,?_⟩
    intro u meets sub
    apply same sub
    intro j l on
    change u j=true
    cases e : u j with
    | true => rfl
    | false =>
      have incl : EveryQuote.Sub m u (Erase s j) := by
        intro i hi y
        apply (erase_on _ _ _).mpr
        refine ⟨sub _ hi y,?_⟩
        intro v;subst i
        exact Bool.noConfusion (Eq.trans e.symm y)
      exact False.elim (every j l on (monotone incl meets))

private theorem restricted {d : Menu} {s : Mark} {i j : Nat} :
    Narrow d s i j=true ↔ d i j=true ∧ s j=true := by
  simp [Narrow,andB]

private theorem choose_row {α : Type} (fallback : α) {n : Nat} {P : Nat → α → Prop}
    (h : ∀i,i<n → ∃x,P i x) : ∃w : Nat → α,∀i,i<n → P i (w i) := by
  have all : ∀i,∃x,i<n → P i x := by
    intro i
    by_cases l : i<n
    · obtain ⟨x,y⟩ := h i l;exact ⟨x,fun _ => y⟩
    · exact ⟨fallback,fun k => False.elim (l k)⟩
  exact ⟨fun i => Classical.choose (all i),fun i => Classical.choose_spec (all i)⟩

theorem cover_law : CoverLaw := by
  intro n m d s
  constructor
  · intro all
    obtain ⟨w,info⟩ := choose_row 0 (P:=fun i j => j<m ∧ d i j=true ∧ s j=true) (n:=n) all
    exact ⟨w,fun i l => ⟨(info i l).1,restricted.mpr (info i l).2⟩⟩
  · rintro ⟨w,h⟩ i l
    exact ⟨w i,(h i l).1,restricted.mp (h i l).2⟩

private theorem in_range {n m : Nat} {d : Menu} {w : View} (h : Choices n m d w) :
    Serial n m d w<Volume n m d := RuleBook.range_law _ _ _ _ h

theorem empty_law : EmptyLaw := by
  intro n m d
  constructor
  · intro z
    apply Classical.byContradiction
    intro no
    have h : ∀i,i<n → ∃j,j<m ∧ d i j=true := by
      intro i l
      apply Classical.byContradiction
      intro none
      refine no ⟨i,l,?_⟩
      intro j lj
      cases e : d i j with
      | false => rfl
      | true => exact False.elim (none ⟨j,lj,e⟩)
    obtain ⟨w,v⟩ := choose_row 0 h
    exact Nat.not_lt_zero _ (Eq.mp (congrArg (fun b => Serial n m d w<b) z) (in_range v))
  · rintro ⟨i,li,no⟩
    change Volume n m d=0
    apply Nat.eq_zero_of_not_pos
    intro l
    obtain ⟨w,h,_⟩ := fill_law n m d 0 l
    exact Bool.noConfusion (Eq.trans (Eq.symm (no _ (h i li).1)) (h i li).2)

theorem union_law : UnionLaw := by
  intro n m d w h i l
  exact ⟨w i,(h _ l).1,(h _ l).2,(name_law _ _ _).mpr ⟨i,l,rfl⟩⟩

private theorem unpack {n m : Nat} {d : Menu} {s : Mark} {w : View}
    (h : Choices n m (Narrow d s) w) :
    Choices n m d w ∧ EveryQuote.Sub m (Names n w) s := by
  refine ⟨fun i l => ⟨(h i l).1,(restricted.mp (h i l).2).1⟩,?_⟩
  intro j _ member
  obtain ⟨i,l,e⟩ := (name_law _ _ _).mp member
  change w i=j at e
  subst j
  exact (restricted.mp (h _ l).2).2

theorem fibre_law : FibreLaw := by
  intro n m d s w small
  constructor
  · rintro ⟨ok,e⟩ i l
    have y : Names n w (w i)=true := (name_law _ _ _).mpr ⟨i,l,rfl⟩
    exact ⟨(ok _ l).1,restricted.mpr ⟨(ok _ l).2,Eq.trans (Eq.symm (e _ (ok _ l).1)) y⟩⟩
  · intro h
    obtain ⟨ok,sub⟩ := unpack h
    exact ⟨ok,small.2 _ (union_law _ _ _ _ ok) sub⟩

theorem multiplicity_law : MultiplicityLaw := by
  intro n m d s small
  constructor
  · intro z l
    obtain ⟨w,h,id⟩ := fill_law n m (Narrow d s) _ l
    exact ⟨w,(fibre_law _ _ _ _ _ small).mpr h,id⟩
  · intro w h
    have c := (fibre_law _ _ _ _ _ small).mp h
    exact ⟨in_range c,fun v y => RuleBook.unique_law _ _ _ _ _ c ((fibre_law _ _ _ _ _ small).mp y)⟩

theorem range_law : RangeLaw := by
  intro n m d s small
  obtain ⟨w,c⟩ := (cover_law _ _ _ _).mp small.1
  have a := (fibre_law _ _ _ _ _ small).mpr c
  exact ⟨Serial n m d w,in_range a.1,w,a,rfl⟩

private theorem eq_names {n m : Nat} {d : Menu} {w v : View}
    (a : Choices n m d w) (b : Choices n m d v)
    (e : Serial n m d w=Serial n m d v) : EqualOn m (Names n w) (Names n v) := by
  have eq : ∀i,i<n → w i=v i := (RuleBook.unique_law _ _ _ _ _ a b).mp e
  apply same
  · intro j _ on
    obtain ⟨i,l,id⟩ := (name_law _ _ _).mp on
    exact (name_law _ _ _).mpr ⟨i,l,Eq.trans (eq _ l).symm id⟩
  · intro j _ on
    obtain ⟨i,l,id⟩ := (name_law _ _ _).mp on
    exact (name_law _ _ _).mpr ⟨i,l,Eq.trans (eq _ l) id⟩

private theorem same_page {n m z : Nat} {d : Menu} {s u : Mark}
    (a : NamesAt n m d z s) (b : NamesAt n m d z u) : EqualOn m s u := by
  obtain ⟨w,⟨cw,sw⟩,idw⟩ := a
  obtain ⟨v,⟨cv,sv⟩,idv⟩ := b
  intro j l
  exact Eq.trans (Eq.symm (sw _ l))
    (Eq.trans (eq_names cw cv (Eq.trans idw (Eq.symm idv)) j l) (sv _ l))

private theorem print_rows (n m : Nat) (d : Menu) :
    ∃v : Menu,∀z,z<Volume n m d → NamesAt n m d z (v z) := by
  apply choose_row (fun _ => false)
  intro z l
  obtain ⟨w,c,id⟩ := fill_law _ _ _ _ l
  exact ⟨Names n w,w,⟨c,fun _ _ => rfl⟩,id⟩

theorem bound_law : BoundLaw := by
  intro n m d
  obtain ⟨v,h⟩ := print_rows n m d
  refine ⟨v,?_⟩
  intro s small
  obtain ⟨z,l,mem⟩ := range_law n m d s small
  exact ⟨z,l,same_page mem (h _ l)⟩

private theorem set_hit (w : View) (i x : Nat) : SetAt w i x i=x := by simp [SetAt,choose,sameN]

private theorem set_skip {i j : Nat} {w : View} {x : Nat} (e : i≠j) :
    SetAt w i x j=w j := by simp [SetAt,choose,sameN,e]

private theorem set_ok {n m i x : Nat} {d : Menu} {w : View}
    (c : Choices n m d w) (b : x<m) (yes : d i x=true) : Choices n m d (SetAt w i x) := by
  intro j l
  by_cases e : i=j
  · subst j;rw [set_hit];exact ⟨b,yes⟩
  · rw [set_skip e];exact c _ l

theorem build_law : BuildLaw := by
  rintro n m d i j x y w ⟨hi,hj,ne,lx,ly,diff,cx,jx,cy⟩ c
  have a := set_ok c lx jx
  have left := set_ok a ly cy
  have right := set_ok a lx cx
  refine ⟨left,right,?_,?_⟩
  · intro eq
    have e : SetAt (SetAt w j x) i y i=SetAt (SetAt w j x) i x i :=
      (RuleBook.unique_law _ _ _ _ _ left right).mp eq i hi
    rw [set_hit,set_hit] at e
    exact diff e.symm
  · intro u _ has
    obtain ⟨p,hp,eq⟩ := (name_law _ _ _).mp has
    change SetAt (SetAt w j x) i x p=u at eq
    apply (name_law _ _ _).mpr
    by_cases v : i=p
    · subst p;rw [set_hit] at eq
      exact ⟨j,hj,by rw [set_skip ne,set_hit];exact eq⟩
    · rw [set_skip v] at eq
      exact ⟨p,hp,by rw [set_skip v];exact eq⟩

private theorem comparable {n m : Nat} {d : Menu} {w v : View}
    (no : ¬Crossing n m d) (a : Choices n m d w) (b : Choices n m d v)
    (inc : EveryQuote.Sub m (Names n v) (Names n w)) :
    Serial n m d w=Serial n m d v := by
  apply (RuleBook.unique_law _ _ _ _ _ a b).mpr
  intro i l
  have y := inc (v i) (b i l).1 ((name_law n v _).mpr ⟨i,l,rfl⟩)
  obtain ⟨j,lj,e⟩ := (name_law _ _ _).mp y
  change w j=v i at e
  by_cases eq : w i=v i
  · exact eq
  · have diff : i≠j := fun p => eq (Eq.trans (congrArg w p) e)
    exact False.elim (no ⟨i,j,v i,w i,l,lj,diff,(b i l).1,(a i l).1,
       Ne.symm eq,(b i l).2,by rw [← e];exact (a j lj).2,(a i l).2⟩)

theorem read_law : ReadLaw := by
  rintro n m d w v ⟨a,b,ne,inc⟩
  exact Classical.byContradiction (fun no => ne (comparable no a b inc))

theorem detect_law : DetectLaw := by
  intro n m d
  constructor
  · rintro ⟨w,v,h⟩
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (in_range h.1),read_law _ _ _ _ _ h⟩
  · rintro ⟨pos,i,j,x,y,c⟩
    obtain ⟨w,ok,_⟩ := fill_law n m d 0 pos
    exact ⟨_,_,build_law _ _ _ _ _ _ _ _ c ok⟩

theorem two_law : TwoLaw := by
  rintro n m d w v ⟨a,b,_,sub⟩
  by_cases h : Minimal n m d (Names n w)
  · exact Or.inl (h.2 _ (union_law _ _ _ _ b) sub)
  · exact Or.inr h

private theorem bypass {n m : Nat} {d : Menu} {w v : View} {s : Mark}
    (r : Redundant n m d w v) (small : Minimal n m d s) :
    ∃z,z<Volume n m d ∧ z≠Serial n m d w ∧ NamesAt n m d z s := by
  obtain ⟨z,l,has⟩ := range_law n m d s small
  by_cases e : z=Serial n m d w
  · subst z
    obtain ⟨a,b,ne,sub⟩ := r
    have link := same_page (s:=Names n w) ⟨w,⟨a,fun _ _ => rfl⟩,rfl⟩ has
    have inc : EveryQuote.Sub m (Names n v) s :=
      fun j h on => Eq.trans (Eq.symm (link _ h)) (sub _ h on)
    exact ⟨_,in_range b,Ne.symm ne,v,⟨b,small.2 _ (union_law _ _ _ _ b) inc⟩,rfl⟩
  · exact ⟨z,l,e,has⟩

theorem short_law : ShortLaw := by
  intro n m d w v r
  let p := Serial n m d w
  let q := Volume n m d-1
  obtain ⟨book,h⟩ := print_rows n m d
  refine ⟨fun i => book (if i=p then q else i),?_⟩
  intro s small
  obtain ⟨z,l,ne,atZ⟩ := bypass r small
  have eq := same_page atZ (h z l)
  change z<Volume n m d at l
  change z≠p at ne
  have bound : p<Volume n m d := in_range r.1
  by_cases low : z<q
  · exact ⟨z,low,by simpa [ne] using eq⟩
  · have endSlot : z=q := by unfold q at *;omega
    have earlier : p<q := by unfold q at *;omega
    subst z
    exact ⟨p,earlier,by simpa using eq⟩

private theorem clean_set {n m : Nat} {d : Menu} {w : View}
    (no : ¬Crossing n m d) (a : Choices n m d w) : Minimal n m d (Names n w) := by
  refine ⟨union_law _ _ _ _ a,?_⟩
  intro s hits sub
  obtain ⟨v,sel⟩ := (cover_law _ _ _ _).mp hits
  obtain ⟨b,p⟩ := unpack sel
  have inner : EveryQuote.Sub m (Names n v) (Names n w) :=
    fun j l on => sub j l (p j l on)
  have eq := eq_names a b (comparable no a b inner)
  exact same sub (fun j l on => p j l (Eq.trans (Eq.symm (eq _ l)) on))

private theorem transport {n m : Nat} {d : Menu} {s u : Mark}
    (small : Minimal n m d s) (e : EqualOn m s u) : Minimal n m d u := by
  have left : EveryQuote.Sub m s u := fun j l on => Eq.trans (Eq.symm (e _ l)) on
  refine ⟨monotone left small.1,?_⟩
  intro v hit sub
  have inner : EveryQuote.Sub m v s := fun j l on => Eq.trans (e _ l) (sub _ l on)
  exact fun j l => Eq.trans (small.2 _ hit inner _ l) (e _ l)

theorem index_law : IndexLaw := by
  intro n m d no
  refine ⟨?_,?_,?_,?_⟩
  · rintro z s ⟨w,⟨a,e⟩,i⟩
    change Serial n m d w=z at i
    subst z
    exact ⟨in_range a,transport (clean_set no a) e⟩
  · intro z l
    obtain ⟨w,c,id⟩ := fill_law n m d z l
    exact ⟨Names n w,w,⟨c,fun _ _ => rfl⟩,id⟩
  · intro s small
    obtain ⟨z,_,has⟩ := range_law n m d s small
    exact ⟨z,has⟩
  · intro z y s u x j
    constructor
    · intro e
      change z=y at e
      subst z;exact same_page x j
    · intro e
      obtain ⟨w,⟨a,es⟩,iz⟩ := x
      obtain ⟨v,⟨b,eu⟩,iy⟩ := j
      have inc : EveryQuote.Sub m (Names n v) (Names n w) := by
        intro h l on
        exact Eq.trans (es h l) (Eq.trans (e h l) (Eq.trans (Eq.symm (eu h l)) on))
      exact Eq.trans (Eq.symm iz) (Eq.trans (comparable no a b inc) iy)

private theorem cheap {n m : Nat} {d : Menu} {w v : View} (h : Redundant n m d w v) :
    Saves n m d := by
  have p := in_range h.1
  exact ⟨Volume n m d-1,show Volume n m d-1<Volume n m d by omega,short_law _ _ _ _ _ h⟩

theorem exact_law : ExactLaw := by
  intro n m d
  constructor
  · intro cost
    by_cases z : Volume n m d=0
    · exact Or.inl ((empty_law _ _ _).mp z)
    · right;intro overlap
      obtain ⟨w,v,r⟩ := (detect_law n m d).mpr ⟨Nat.pos_of_ne_zero z,overlap⟩
      obtain ⟨q,l,c⟩ := cheap r
      exact Nat.not_le_of_gt l ((cost q).mp c)
  · rintro (none|disjoint)
    · have z : Volume n m d=0 := (empty_law _ _ _).mpr none
      intro q;constructor
      · exact fun _ => Nat.le_trans (Nat.le_of_eq z) (Nat.zero_le _)
      · intro _
        refine ⟨fun _ _ => false,?_⟩
        intro s valid
        obtain ⟨i,l,_⟩ := range_law _ _ _ _ valid
        exact False.elim (Nat.not_lt_zero i (Eq.mp (congrArg (fun y => i<y) z) l))
    · exact fun q => space_law _ _ _ _ q (index_law _ _ _ disjoint)

theorem save_law : SaveLaw := by
  intro n m d
  constructor
  · rintro ⟨q,l,c⟩
    apply (detect_law _ _ _).mpr
    refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) l,?_⟩
    apply Classical.byContradiction
    intro no
    exact Nat.not_le_of_gt l ((space_law _ _ _ _ q (index_law _ _ _ no)).mp c)
  · rintro ⟨w,v,r⟩;exact cheap r

theorem reduced_law : ReducedLaw := by
  intro n m d clean
  constructor
  · intro exactProduct i j x li lj lx a b
    rcases (exact_law _ _ _).mp exactProduct with ⟨p,hp,blank⟩|none
    · have ii := clean p i hp li (fun y hy on => False.elim (Bool.noConfusion
        (Eq.trans (Eq.symm (blank _ hy)) on)))
      have jj := clean p j hp lj (fun y hy on => False.elim (Bool.noConfusion
        (Eq.trans (Eq.symm (blank _ hy)) on)))
      exact Eq.trans (Eq.symm ii) jj
    · by_cases e : i=j
      · exact e
      · apply clean i j li lj
        intro y ly yes
        by_cases z : x=y
        · subst y;exact b
        · exact False.elim (none ⟨i,j,x,y,li,lj,e,lx,ly,z,a,b,yes⟩)
  · intro ns
    apply (exact_law _ _ _).mpr
    right
    rintro ⟨i,j,x,y,hi,hj,ne,lx,_,_,a,b,_⟩
    exact ne (ns i j x hi hj lx a b)

private theorem lifted_row (s : Mark) (i : Nat) : AsQuote s (i+1)=s i := by
  simp [AsQuote,minus,one,zero,sameN,andB,notB]

private theorem need_iff {t k m : Nat} {d : Menu} {s q : Mark}
    (rel : ∀j,j<m → q (j+1)=s j) :
    Required t k (m+1) (Bill d) FirstOnly 0 q ↔ Meets (Ways t k) m (Rivals t k d) s := by
  constructor
  · intro req b l
    have happy : Accepts (Ways t k) m (Rivals t k d) (Rivals t k d b)=true :=
      (witness_law _ _ _ _).mpr ⟨b,l,fun _ _ y => y⟩
    obtain ⟨ord,matchRow⟩ := SameScore.probe_law m (Rivals t k d b)
    obtain ⟨j,lj,on,before⟩ := req _ ord ((sample_law _ _ _ _ _).mpr happy)
    cases j with
    | zero => exact False.elim (Nat.lt_irrefl _ before)
    | succ j =>
      have hj := Nat.lt_of_succ_lt_succ lj
      have bit : Early (TryFirst m (Rivals t k d b)) j=true :=
        decide_eq_true (show TryFirst m (Rivals t k d b) (j+1)<TryFirst m (Rivals t k d b) 0 from before)
      exact ⟨j,hj,Eq.trans (Eq.symm (matchRow j hj)) bit,Eq.trans (rel j hj).symm on⟩
  · intro hit r ord done
    obtain ⟨b,l,all⟩ := (witness_law _ _ _ _).mp ((SameScore.decision_law _ _ _ _ _ ord).mp done)
    obtain ⟨j,hj,has,on⟩ := hit b l
    exact ⟨j+1,Nat.succ_lt_succ hj,Eq.trans (rel _ hj) on,
      show r (j+1)<r 0 from of_decide_eq_true (all j hj has)⟩

theorem review_law : ReviewLaw := by
  intro t k m d s
  exact need_iff (fun j _ => lifted_row s j)

private theorem focus (t k m : Nat) (d : Menu) : Focus t k (m+1) (Bill d) FirstOnly 0 := by
  refine ⟨⟨?_,?_⟩,Nat.zero_lt_succ _,rfl⟩
  · intro a _ _
    exact ⟨0,Nat.zero_lt_succ _,rfl,fun _ _ _ => rfl⟩
  · intro i _ on
    have e : i=0 := of_decide_eq_true on
    subst i
    have empty : ∀n,size n (fun _ => false)=0 := by intro n;induction n <;> simp_all [size]
    refine ⟨fun _ => false,Nat.le_trans (Nat.le_of_eq (empty t)) (Nat.zero_le _),fun _ _ _ => rfl,?_⟩
    intro j _ ne _
    have diff : j≠0 := Ne.symm ne
    simp [eqB,off,FirstOnly,zero,sameN,diff]

private theorem group_ok {m : Nat} {q : Mark} (blank : q 0=false) : Group (m+1) FirstOnly q := by
  intro j _ on
  cases j with
  | zero => exact Bool.noConfusion (Eq.trans blank.symm on)
  | succ j => simp [eqB,off,FirstOnly,zero,sameN]

private theorem denied {t k m : Nat} {d : Menu} {s q : Mark} (blank : q 0=false)
    (rel : ∀j,j<m → q (j+1)=s j) :
    Gate t k (m+1) (Bill d) FirstOnly 0 q=false ↔ Meets (Ways t k) m (Rivals t k d) s :=
  Iff.trans (Iff.symm (group_law _ _ _ _ _ _ _ (focus t k m d) (group_ok blank))) (need_iff rel)

private theorem erased (s : Mark) (j i : Nat) :
    Erase (AsQuote s) (j+1) (i+1)=Erase s j i := by
  simp [Erase,lifted_row,sameN]

theorem minimal_law : MinimalLaw := by
  intro t k m d s
  have head : AsQuote s 0=false := rfl
  have a := denied (t:=t) (k:=k) (d:=d) (m:=m) head (fun j _ => lifted_row s j)
  have cut := fun j => denied (t:=t) (k:=k) (d:=d) (m:=m)
    (q:=Erase (AsQuote s) (j+1)) (s:=Erase s j) rfl (fun i _ => erased _ _ i)
  constructor
  · rintro ⟨_,hit,need⟩
    apply (delete_law _ _ _ _).mpr
    refine ⟨a.mp hit,?_⟩
    intro j hj on keep
    have e := need (j+1) (Nat.succ_lt_succ hj) (Eq.trans (lifted_row s j) on)
    exact Bool.noConfusion (Eq.trans (Eq.symm e) ((cut j).mpr keep))
  · intro small
    obtain ⟨hit,need⟩ := (delete_law _ _ _ _).mp small
    refine ⟨group_ok head,a.mpr hit,?_⟩
    intro x l on
    cases x with
    | zero => exact Bool.noConfusion (Eq.trans head.symm on)
    | succ j =>
      have no := need j (Nat.lt_of_succ_lt_succ l) (Eq.trans (lifted_row s j).symm on)
      change Gate t k (m+1) (Bill d) FirstOnly 0 (Erase (AsQuote s) (j+1))=true
      cases e : Gate t k (m+1) (Bill d) FirstOnly 0 (Erase (AsQuote s) (j+1)) with
      | true => rfl
      | false => exact False.elim (no ((cut j).mp e))

end Overcount
