import Redactions

/-! One withheld comparison per line, repeated at every candidate quote.
    Compare sets of possible conclusions without assigning any probabilities. -/
namespace CommonTerms
open RunNames LineItems Shortest Withheld Redactions

def Hidden : Nat → Nat → Nat → Prop :=
fun t h x => both (leN t x) (ltN x (addN t h))

def Tied : Nat → Nat → Nat → Menu → Prop :=
fun t h m d => allN (fun x => allN (fun i => allN (fun j =>
  implies (Hidden t h x) (implies (ltN i m) (implies (ltN j m)
    (eqB (d i x) (d j x)))))))

def Silent : Nat → Nat → Nat → Menu → Prop :=
fun t h m d => allN (fun x => allN (fun i => implies (Hidden t h x)
  (implies (ltN i m) (eqB (d i x) off))))

def Strike : Nat → Nat → Nat → Menu → Prop :=
fun t h m d => someN (fun x => both (Hidden t h x)
  (allN (fun i => implies (ltN i m) (Miss d i x))))

def Override : Nat → Menu → Bool → Menu :=
fun t d b i x => selectBit (before x t) (d i x) b

def SharedMatch : Nat → Nat → Nat → Menu → Prop :=
fun t h m d => someMenu (fun e => both (Agrees t m d e)
  (both (Tied t h m e) (Whole (addN t h) m e)))

def Shared : Nat → Nat → Nat → Menu → Nat → Prop :=
fun t h m d k => someMenu (fun e => both (Agrees t m d e)
  (both (Tied t h m e) (Cost (addN t h) m e k)))

def SameResults : Nat → Nat → Nat → Menu → Prop :=
fun t h m d => both (iffP (SharedMatch t h m d) (CouldMatch t h m d))
  (allN (fun k => iffP (Shared t h m d k) (Attains t h m d k)))

def EqualCase : Nat → Nat → Nat → Prop :=
fun u z h => either (leN (Ceiling u h z) one) (both (eqN z zero) (eqN u two))

def Comparison : Nat → Nat → Menu → Nat → Nat → Prop :=
fun t m d u z => both (Report t m d u z) (allN (fun h => implies (ltN zero h)
  (both (iffP (SharedMatch t h m d) (ltN zero z))
    (both (allN (fun k => iffP (Shared t h m d k)
      (either (eqN k one) (both (eqN z zero) (eqN k u)))))
      (iffP (SameResults t h m d) (EqualCase u z h))))))

def SameBack : Nat → Nat → Nat → Menu → Menu → Prop :=
fun t h m d e => allN (fun x => allN (fun i =>
  implies (Hidden t h x) (implies (ltN i m) (eqB (d i x) (e i x)))))

def Covered : Nat → Nat → Nat → Menu → Prop :=
fun t h m d => allMenu (fun e => implies (SameBack t h m d e)
  (allN (fun k => implies (Cost (addN t h) m e k) (Shared t h m e k))))

def Challenge : Nat → Nat → Menu → Menu :=
fun t a d i x => selectBit (before x t) (notB (d i a)) (d i x)

def Mixed : Menu :=
fun i x => orB (sameN x one) (sameN i zero)

def QuietLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMenu (fun e => allN (fun k =>
  implies (Agrees t m d e) (implies (Silent t h m e)
    (iffP (Cost (addN t h) m e k) (Cost t m d k)))))))))

def HitLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  implies (ltN zero m) (implies (Strike t h m d) (Cost (addN t h) m d one))))))

def CasesLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  implies (Tied t h m d) (either (Silent t h m d) (Strike t h m d))))))

def MatchLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  iffP (SharedMatch t h m d) (CouldMatch t h m d)))))

def SpectrumLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allN (fun k =>
  implies (ltN zero h) (implies (ltN zero m)
    (iffP (Shared t h m d k) (either (eqN k one) (Cost t m d k)))))))))

def PauseLaw : Prop :=
allN (fun t => allN (fun h => allN (fun j => allN (fun m => allMenu (fun d => allN (fun k =>
  implies (ltN zero m) (implies (ltN zero h) (implies (ltN zero j)
    (iffP (Shared t h m d k) (Shared t j m d k))))))))))

def CompareLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun u => allN (fun z =>
  implies (ltN zero m) (implies (Report t m d u z) (Comparison t m d u z)))))))

def BreakLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  implies (ltN zero m) (implies (ltN zero t)
    (implies (deny (Silent t h m d)) (implies (deny (Strike t h m d))
      (someN (fun a => both (Hidden t h a)
        (both (SameBack t h m d (Challenge t a d))
          (both (Whole t m (Challenge t a d)) (Cost (addN t h) m (Challenge t a d) two))))))))))))

def BoundaryLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  implies (ltN zero m) (implies (ltN zero t) (implies (ltN zero h)
    (iffP (Covered t h m d) (either (Silent t h m d) (Strike t h m d)))))))))

def MixedLaw : Prop :=
both (Covered one two two Mixed) (deny (Tied one two two Mixed))

def EmptyLaw : Prop :=
allN (fun t => allN (fun h => allMenu (fun d =>
  both (deny (SharedMatch t h zero d)) (allN (fun k => iffP (Shared t h zero d k) (eqN k zero))))))

def NoHiddenLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d =>
  SameResults t zero m d)))

private theorem exposed {t h m k : Nat} {d e : Menu} {w : View}
    (same : Agrees t m d e) (cover : Exposes t m k d w) : Exposes (t+h) m k e w := by
  intro i hi
  obtain ⟨a,ha,v,b⟩ := cover i hi
  exact ⟨a,ha,Nat.lt_of_lt_of_le v (Nat.le_add_right _ _), Eq.trans (Eq.symm (same _ _ hi v)) b⟩

private theorem narrow {t h m k : Nat} {d e : Menu} {w : View}
    (same : Agrees t m d e) (no : Silent t h m e)
    (cover : Exposes (t+h) m k e w) : Exposes t m k d w := by
  intro i hi
  obtain ⟨a,ha,v,b⟩ := cover i hi
  by_cases x : w a<t
  · exact ⟨a,ha,x,Eq.trans (same _ _ hi x) b⟩
  · exact Bool.noConfusion (show true=false from
      Eq.trans (Eq.symm b) (no _ _ ⟨Nat.le_of_not_gt x,v⟩ hi))

theorem quiet_law : QuietLaw := by
  intro t h m d e k same zeroes
  constructor
  · rintro ⟨w,c,lim⟩
    exact ⟨w,narrow same zeroes c,fun a v f => lim a v (exposed same f)⟩
  · rintro ⟨w,c,lim⟩
    exact ⟨w,exposed same c,fun a v f => lim a v (narrow same zeroes f)⟩

theorem hit_law : HitLaw := by
  rintro t h m d hm ⟨a,⟨_,ha⟩,strike⟩
  refine ⟨fun _ => a,?_,?_⟩
  · intro i hi
    exact ⟨0,show 0<1 by decide,ha,strike i hi⟩
  · intro k w e
    obtain ⟨b,hb,_⟩ := e 0 hm
    change b<k at hb
    change 1≤k
    omega

private theorem missed {t h m : Nat} {d : Menu} (no : ¬Silent t h m d) :
    ∃ x, Hidden t h x ∧ ∃ i,i<m ∧ d i x=true := by
  apply Classical.byContradiction
  intro none
  apply no
  intro x i hx hi
  cases e : d i x
  · rfl
  · exact (none ⟨x,hx,i,hi,e⟩).elim

private theorem ties {t h m : Nat} {d : Menu} (all : Tied t h m d)
    (no : ¬Silent t h m d) : Strike t h m d := by
  obtain ⟨x,hx,i,hi,e⟩ := missed no
  exact ⟨x,hx,fun j hj => Eq.trans (Eq.symm (all x i j hx hi hj)) e⟩

theorem cases_law : CasesLaw := by
  intro t h m d all
  by_cases z : Silent t h m d
  · exact Or.inl z
  · exact Or.inr (ties all z)

private theorem front (t : Nat) (d : Menu) (b : Bool) (i x : Nat) (e : x<t) :
    Override t d b i x=d i x := by simp [Override,selectBit,before,e]

private theorem behind (t : Nat) (d : Menu) (b : Bool) (i x : Nat) (e : t≤x) :
    Override t d b i x=b := by simp [Override,selectBit,before,Nat.not_lt_of_ge e]

private theorem open_prefix (t m : Nat) (d : Menu) (b : Bool) :
    Agrees t m d (Override t d b) := fun _ _ _ hx => (front _ _ _ _ _ hx).symm

private theorem copies (t h m : Nat) (d : Menu) (b : Bool) :
    Tied t h m (Override t d b) :=
  fun _ _ _ hx _ _ => Eq.trans (behind _ _ _ _ _ hx.1) (Eq.symm (behind _ _ _ _ _ hx.1))

theorem match_law : MatchLaw := by
  intro t h m d
  constructor
  · rintro ⟨e,s,_,c⟩
    exact ⟨e,s,c⟩
  · intro hit
    obtain ⟨i,hi,v⟩ := (Redactions.match_law t h m d).mp hit
    refine ⟨Override t d off,open_prefix _ _ _ _,copies _ _ _ _ _,i,hi,?_⟩
    intro x _
    by_cases e : x<t
    · exact Eq.trans (front _ _ _ _ _ e) (v _ e)
    · exact behind _ _ _ _ _ (Nat.le_of_not_gt e)

private theorem same_cost {t m k j : Nat} {d : Menu} (x : Cost t m d k) (y : Cost t m d j) : k=j := by
  obtain ⟨w,a⟩ := x
  obtain ⟨v,b⟩ := y
  exact unique_law _ _ _ _ _ _ _ a b

theorem spectrum_law : SpectrumLaw := by
  intro t h m d k hh hm
  constructor
  · rintro ⟨e,same,tie,c⟩
    rcases cases_law t h m e tie with z|b
    · exact Or.inr ((quiet_law _ _ _ _ _ _ same z).mp c)
    · exact Or.inl (same_cost c (hit_law t h m e hm b))
  · rintro (e|c)
    · change k=one at e
      subst k
      have s : Strike t h m (Override t d lit) :=
        ⟨t,⟨Nat.le_refl _,Nat.lt_add_of_pos_right hh⟩,
          fun i _ => behind t d lit i t (Nat.le_refl _)⟩
      exact ⟨_,open_prefix _ _ _ _,copies _ _ _ _ _,hit_law _ _ _ _ hm s⟩
    · have z : Silent t h m (Override t d off) :=
        fun x i hx _ => behind _ _ _ _ _ hx.1
      exact ⟨_,open_prefix _ _ _ _,copies _ _ _ _ _,(quiet_law _ _ _ _ _ _ (open_prefix _ _ _ _) z).mpr c⟩

theorem pause_law : PauseLaw := by
  intro t h j m d k hm hh hj
  exact (spectrum_law _ _ _ _ _ hh hm).trans (spectrum_law _ _ _ _ _ hj hm).symm

private theorem public_cost {t m u z : Nat} {d : Menu} (hm : 0<m) (report : Report t m d u z) :
    (Whole t m d ↔ 0<z) ∧ ∀ k,Cost t m d k ↔ z=0 ∧ k=u := by
  have p := report 1 (show 0<1 by decide)
  have a : Whole t m d ↔ 0<z :=
    (Redactions.match_law t 1 m d).symm.trans p.1
  refine ⟨a,?_⟩
  intro k
  have atZero : z=0 → ∃ y,Cost t m d y ∧ y=u := by
    intro e
    have miss : ¬Whole t m d := fun v => (Nat.ne_of_gt (a.mp v)) e
    obtain ⟨y,c⟩ := (find_law _ _ _).mp miss
    have y0 : 0<y := by
      by_cases q : y=0
      · have f : m=0 := (bound_law _ _ _ _ c).2.2.mp q
        omega
      · omega
    have possible : Attains t 1 m d y :=
      ⟨_,open_prefix _ _ _ _,(quiet_law _ _ _ _ _ _ (open_prefix _ _ _ _)
        (show Silent t 1 m (Override t d off) from fun x i hx _ => behind _ _ _ _ _ hx.1)).mpr c⟩
    have le := ((p.2 y).mp possible).2
    change y≤u+min 1 z at le
    have b : u≤u+min 1 z := by omega
    obtain ⟨x,s,_,_,limit⟩ := (p.2 u).mpr ⟨show 0<u by omega,b⟩
    have saved := c
    obtain ⟨_,v,_⟩ := c
    have q : u≤y := limit _ _ (exposed s v)
    exact ⟨y,saved,by omega⟩
  constructor
  · intro x
    have q := (find_law t m d).mpr ⟨k,x⟩
    have eq : z=0 := by by_cases hz : 0<z; exact (q (a.mpr hz)).elim;omega
    obtain ⟨_,v,c⟩ := atZero eq
    exact ⟨eq,(same_cost x v).trans c⟩
  · rintro ⟨e,f⟩
    obtain ⟨y,v,c⟩ := atZero e
    rwa [f,←c]

private theorem shared_prices {t m u z h : Nat} {d : Menu} (hm : 0<m) (report : Report t m d u z)
    (hh : 0<h) (k : Nat) :
    Shared t h m d k ↔ k=1 ∨ (z=0 ∧ k=u) := by
  have b := (public_cost hm report).2 k
  have p : Shared t h m d k ↔ k=1 ∨ Cost t m d k := spectrum_law _ _ _ _ _ hh hm
  rw [p,b]

theorem compare_law : CompareLaw := by
  intro t m d u z hm r
  refine ⟨r,?_⟩
  intro h hh
  have p := r h hh
  have prices := shared_prices hm r hh
  have same := match_law t h m d
  have upper : Ceiling u h z=u+min h z := rfl
  refine ⟨same.trans p.1,prices,?_⟩
  constructor
  · intro s
    by_cases small : Ceiling u h z≤1
    · exact Or.inl small
    · have eq := (s.2 2).mpr ((p.2 2).mpr
        ⟨show 0<2 by decide,show 2≤Ceiling u h z by omega⟩)
      rcases (prices 2).mp eq with bad|⟨z0,b⟩
      · omega
      · exact Or.inr ⟨z0,b.symm⟩
  · intro e
    refine ⟨same,?_⟩
    intro k
    constructor
    · rintro ⟨x,a,_,c⟩
      exact ⟨x,a,c⟩
    · intro ok
      obtain ⟨lo,hi⟩ := (p.2 k).mp ok
      change 0<k at lo
      change k≤Ceiling u h z at hi
      apply (prices k).mpr
      change u+min h z≤1 ∨ z=0 ∧ u=2 at e
      omega

private theorem top_left (t a : Nat) (d : Menu) (i x : Nat) (hx : x<t) :
    Challenge t a d i x = !d i a := by simp [Challenge,selectBit,before,hx,notB]

private theorem top_right (t a : Nat) (d : Menu) (i x : Nat) (hx : t≤x) :
    Challenge t a d i x=d i x := by simp [Challenge,selectBit,before,Nat.not_lt_of_ge hx]

theorem break_law : BreakLaw := by
  intro t h m d hm ht some no
  obtain ⟨a,ha,i,hi,di⟩ := missed some
  have same : SameBack t h m d (Challenge t a d) :=
    fun x j hx _ => (top_right _ _ _ _ _ hx.1).symm
  have original : Whole t m (Challenge t a d) := by
    refine ⟨i,hi,?_⟩
    intro x hx
    rw [top_left _ _ _ _ _ hx,di]
    rfl
  have each : ∀ x,∃ j,j<m ∧ (x<t+h → Challenge t a d j x=false) := by
    intro x
    by_cases e : x<t
    · exact ⟨i,hi,fun _ => (top_left _ _ _ _ _ e).trans (by rw [di];rfl)⟩
    · by_cases l : x<t+h
      · have w : Hidden t h x := ⟨Nat.le_of_not_gt e,l⟩
        apply Classical.byContradiction
        intro none
        refine no ⟨x,w,?_⟩
        intro j hj
        cases u : d j x
        · exact (none ⟨j,hj,fun _ => Eq.trans (Eq.symm (same _ _ w hj)) u⟩).elim
        · exact u
      · exact ⟨0,hm,fun r => (l r).elim⟩
  refine ⟨a,ha,same,original,(fun k => if k=0 then 0 else a),?_⟩
  apply (positive_law _ _ 1 _ _).mpr
  constructor
  · intro j _
    by_cases u : d j a=true
    · exact ⟨1,show 1<2 by decide,ha.2,Eq.trans (top_right t a d j a ha.1) u⟩
    · have v : Challenge t a d j 0=true := by
        rw [top_left t a d j 0 ht]
        simp [u]
      exact ⟨0,show 0<2 by decide,Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _),v⟩
  · apply (start_law _ _ _ _).mpr
    intro w
    obtain ⟨j,hj,e⟩ := each (w 0)
    refine ⟨j,hj,?_⟩
    intro x hx v
    change x<1 at hx
    have z : x=0 := by omega
    subst x
    exact e v

private theorem unrestricted {t h m : Nat} {d : Menu} (hm : 0<m) (hh : 0<h)
    (f : Silent t h m d ∨ Strike t h m d) : Covered t h m d := by
  intro e same k price
  apply (spectrum_law t h m e k hh hm).mpr
  rcases f with s|s
  · have u : Silent t h m e :=
      fun x i hx hi => Eq.trans (Eq.symm (same x i hx hi)) (s x i hx hi)
    exact Or.inr ((quiet_law t h m e e k (fun _ _ _ _ => rfl) u).mp price)
  · obtain ⟨x,hx,fails⟩ := s
    have v : Strike t h m e :=
      ⟨x,hx,fun i hi => Eq.trans (Eq.symm (same x i hx hi)) (fails i hi)⟩
    exact Or.inl (same_cost price (hit_law t h m e hm v))

theorem boundary_law : BoundaryLaw := by
  intro t h m d hm ht hh
  refine ⟨?_,unrestricted hm hh⟩
  intro ok
  by_cases z : Silent t h m d
  · exact Or.inl z
  by_cases a : Strike t h m d
  · exact Or.inr a
  obtain ⟨x,_,same,match0,c⟩ := break_law t h m d hm ht z a
  rcases (spectrum_law t h m _ two hh hm).mp (ok _ same two c) with bad|v
  · exact (show 2≠1 by decide) bad |>.elim
  · exact ((find_law _ _ _).mpr ⟨_,v⟩ match0).elim

theorem mixed_law : MixedLaw := by
  constructor
  · apply unrestricted (show 0<2 by decide) (show 0<2 by decide)
    refine Or.inr ⟨1,⟨Nat.le_refl 1,show 1<3 by decide⟩,?_⟩
    intro i _
    rfl
  · intro tie
    have e : true=false := tie 2 0 1
      ⟨show 1≤2 by decide,show 2<3 by decide⟩ (show 0<2 by decide) (show 1<2 by decide)
    contradiction

theorem empty_law : EmptyLaw := by
  intro t h d
  constructor
  · rintro ⟨_,_,_,i,hi,_⟩
    exact Nat.not_lt_zero _ hi
  · intro k
    constructor
    · rintro ⟨e,a,_,c⟩
      exact ((Redactions.empty_law t h d).2 _).mp ⟨e,a,c⟩
    · intro z
      change k=0 at z
      subst k
      exact ⟨Override t d off,open_prefix _ _ _ _,copies _ _ _ _ _,Withheld.empty_law _ _⟩

theorem no_hidden_law : NoHiddenLaw := by
  intro t m d
  refine ⟨match_law _ _ _ _,?_⟩
  intro k
  constructor
  · rintro ⟨e,a,_,c⟩
    exact ⟨e,a,c⟩
  · rintro ⟨e,a,c⟩
    refine ⟨e,a,?_,c⟩
    intro x _ _ hx _ _
    have a' : t≤x := hx.1
    have b : x<t := hx.2
    omega

end CommonTerms
