import Shortest

/-! All listed quotes stay in the review. One item's comparison cells
    are unavailable. Missing comparisons may vary independently. -/
namespace Withheld
open RunNames LineItems Shortest

def before (i k : Nat) := decide (i < k)
def selectBit (b x y : Bool) := if b then x else y
def clean : Nat → (Nat → Bool) → Bool
  | 0,_ => true
  | t+1,row => clean t row && !(row t)

def Cost : Nat → Nat → Menu → Nat → Prop :=
fun t m d r => someMap (fun w => Minimum t m r d w)

def Public : Nat → Menu → Menu :=
fun h d i x => andB (notB (sameN x h)) (d i x)

def Same : Nat → Nat → Nat → Menu → Menu → Prop :=
fun t m h d e => allN (fun i => allN (fun x =>
  implies (ltN i m) (implies (ltN x t)
    (implies (neN x h) (eqB (d i x) (e i x))))))

def Extends : Nat → Nat → Menu → Menu → Prop :=
fun t m d e => allN (fun i => allN (fun x =>
  implies (ltN i m) (implies (ltN x t)
    (implies (Miss d i x) (Miss e i x)))))

def OpenAt : Nat → Nat → Menu → Nat → Bool :=
fun t h d i => clean t (Public h d i)

def Peak : Nat → Nat → Menu → Menu :=
fun t h d i x => selectBit (sameN x h) (OpenAt t h d i) (d i x)

def Raise : Nat → Menu → Nat → Menu :=
fun h d b i x => orB (d i x) (andB (before i b) (sameN x h))

def Possible : Nat → Nat → Nat → Menu → Nat → Prop :=
fun t m h d r => someMenu (fun e => both (Same t m h d e) (Cost t m e r))

def MayMatch : Nat → Nat → Nat → Menu → Prop :=
fun t m h d => someMenu (fun e => both (Same t m h d e) (Whole t m e))

def Outcome : Nat → Nat → Nat → Nat → Nat → Prop :=
fun t m h r s => someMenu (fun d =>
  both (Cost t m d r) (Cost t m (Public h d) s))

def Fan : Nat → Menu :=
fun s i x => sameN x (successor (least i (minusOne s)))

def FindLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d =>
  iffP (deny (Whole t m d)) (someN (Cost t m d)))))

def BoundLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun r =>
  implies (Cost t m d r) (both (leN r t) (both (leN r m) (iffP (eqN r zero) (eqN m zero))))))))

def CompareLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allMenu (fun e => allN (fun r => allN (fun s =>
  implies (Extends t m d e) (implies (Cost t m d r) (implies (Cost t m e s) (leN s r)))))))))

def OpenLaw : Prop :=
allN (fun t => allN (fun h => allMenu (fun d => allN (fun i =>
  iffP (eqB (OpenAt t h d i) lit)
    (allN (fun x => implies (ltN x t) (implies (neN x h) (eqB (d i x) off))))))))

def MatchLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d =>
  iffP (MayMatch t m h d) (Whole t m (Public h d))))))

def LossLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d =>
  implies (ltN h t) (implies (deny (Whole t m d))
    (iffP (Whole t m (Public h d)) (someN (fun i => both (ltN i m) (OnlyHere t d i h)))))))))

def PeakLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d =>
  implies (ltN h t)
    (both (Same t m h d (Peak t h d))
      (both (deny (Whole t m (Peak t h d)))
        (allMenu (fun e => implies (Same t m h d e) (implies (deny (Whole t m e))
          (Extends t m (Peak t h d) e))))))))))

def StepLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d => allN (fun b =>
  allN (fun r => allN (fun s => implies (ltN b m)
    (implies (Cost t m (Raise h d b) r) (implies (Cost t m (Raise h d (successor b)) s)
      (both (leN s r) (leN r (successor s))))))))))))

def FillLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d => allN (fun s => allN (fun r =>
  implies (ltN h t) (implies (Cost t m d s) (implies (ltN zero r) (implies (leN r s)
    (someN (fun b => both (leN b m) (Cost t m (Raise h d b) r))))))))))))

def IntervalLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d =>
  implies (ltN h t) (implies (ltN zero m)
    (someN (fun u => both (Cost t m (Peak t h d) u)
      (allN (fun r => iffP (Possible t m h d r) (both (ltN zero r) (leN r u)))))))))))

def StableLaw : Prop :=
allN (fun t => allN (fun m => allN (fun h => allMenu (fun d => allN (fun s =>
  implies (ltN h t) (implies (Cost t m (Public h d) s)
    (both (ltN s t) (Cost t m (Peak t h d) s))))))))

def FanLaw : Prop :=
allN (fun t => allN (fun m => allN (fun s => implies (ltN zero s)
  (implies (leN s m) (implies (ltN s t) (Cost t m (Public zero (Fan s)) s))))))

def TravelLaw : Prop :=
allN (fun t => allN (fun m => allN (fun r => allN (fun s =>
  implies (ltN zero m)
    (iffP (Outcome t m zero r s)
      (both (ltN zero r) (both (leN r s) (both (leN s m) (ltN s t)))))))))

def EmptyLaw : Prop :=
allN (fun t => allMenu (fun d => Cost t zero d zero))

private theorem no_quote {t m k : Nat} {d : Menu}
    (e : Cost t m d k) : ¬Whole t m d := by
  obtain ⟨w,a,_⟩ := e
  rintro ⟨i,h,f⟩
  obtain ⟨j,_,lt,x⟩ := a i h
  exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm x) (f _ lt))

private theorem minimize {t m k : Nat} {d : Menu} {w : View}
    (e : Exposes t m k d w) : ∃ r,Cost t m d r := by
  induction k generalizing w with
  | zero => exact ⟨0,w,e,fun q _ _ => Nat.zero_le q⟩
  | succ k ih =>
    by_cases q : ∃ v, Exposes t m k d v
    · obtain ⟨_,x⟩ := q
      exact ih x
    · refine ⟨k+1,w,(positive_law t m k d w).mpr ⟨e,(start_law _ _ _ _).mpr ?_⟩⟩
      intro v
      apply Classical.byContradiction
      exact fun a => q ⟨v,(view_law _ _ _ _ _).mp a⟩

theorem find_law : FindLaw := by
  intro t m d
  constructor
  · intro no
    have e : Exposes t m t d id := by
      intro i hi
      obtain ⟨x,h,e⟩ := (whole_law t m d).mp no i hi
      exact ⟨x,h,h,e⟩
    exact minimize e
  · rintro ⟨_,p⟩
    exact no_quote p

theorem bound_law : BoundLaw := by
  intro t m d r c
  have y := no_quote c
  obtain ⟨w,z⟩ := c
  cases r with
  | zero =>
    have hm : m=0 := (Shortest.empty_law t m d w).mp z
    exact ⟨Nat.zero_le _,Nat.zero_le _,fun _ => hm,fun _ => rfl⟩
  | succ r =>
    have a : Gap t m r d := ⟨(start_law _ _ _ _).mp
      ((positive_law t m r d w).mp z).2,y⟩
    have h : r<m := quote_law _ _ _ _ a
    exact ⟨item_law _ _ _ _ a,h,fun e => (Nat.succ_ne_zero _ e).elim,
      fun e => by change m=0 at e;omega⟩

private theorem enlarge {t m k : Nat} {d e : Menu} {w : View}
    (a : Extends t m d e) (h : Exposes t m k d w) : Exposes t m k e w := by
  intro i hi
  obtain ⟨b,hb,x,z⟩ := h i hi
  exact ⟨b,hb,x,a i _ hi x z⟩

theorem compare_law : CompareLaw := by
  rintro t m d e r s a ⟨w,x,_⟩ ⟨_,_,lim⟩
  exact lim r w (enlarge a x)

private theorem clean_iff (t : Nat) (row : Nat → Bool) :
    clean t row=true ↔ ∀ x,x<t → row x=false := by
  induction t with
  | zero => exact ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim,fun _ => rfl⟩
  | succ t ih =>
    rw [clean,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨f,g⟩ x h
      by_cases e : x=t
      · subst x
        simpa using g
      · exact f _ (by omega)
    · intro a
      exact ⟨fun k e => a k (by omega),by simp [a t (by omega)]⟩

private theorem visible (h : Nat) (d : Menu) (i : Nat) {x : Nat} (ne : x≠h) :
    Public h d i x=d i x := by simp [Public,andB,notB,sameN,ne]

private theorem blank (h : Nat) (d : Menu) (i : Nat) :
    Public h d i h=false := by simp [Public,andB,notB,sameN]

theorem open_law : OpenLaw := by
  intro t h d i
  change clean t (Public h d i)=true ↔ ∀ x,x<t → x≠h → d i x=false
  rw [clean_iff]
  constructor
  · intro f x u ne
    rw [←visible h d i ne]
    exact f x u
  · intro f x u
    by_cases ne : x=h
    · subst x;exact blank _ _ _
    · rw [visible _ _ _ ne];exact f x u ne

private theorem same_public (t m h : Nat) (d : Menu) :
    Same t m h d (Public h d) := fun i _ _ _ ne => Eq.symm (visible _ _ i ne)

private theorem extends_from {t m h : Nat} {d e : Menu} (s : Same t m h d e) :
    Extends t m (Public h d) e := by
  intro i x hi hx v
  change Public h d i x=true at v
  by_cases u : x=h
  · subst x;rw [blank] at v;contradiction
  · rw [visible _ _ _ u] at v
    exact (Eq.symm (s i x hi hx u)).trans v

theorem match_law : MatchLaw := by
  intro t m h d
  constructor
  · rintro ⟨e,a,i,b,c⟩
    refine ⟨i,b,?_⟩
    intro x hx
    by_cases u : x=h
    · subst x;exact blank _ _ _
    · exact Eq.trans (visible h d i u) (Eq.trans (a i x b hx u) (c x hx))
  · intro w
    exact ⟨_,same_public _ _ _ _,w⟩

theorem loss_law : LossLaw := by
  intro t m h d _ no
  constructor
  · rintro ⟨i,hi,a⟩
    have only : ∀ x,x<t → Miss d i x → x=h := by
      intro x hx v
      by_cases e : x=h
      · exact e
      · have f : d i x=false := Eq.trans (Eq.symm (visible h d i e)) (a _ hx)
        exact (Bool.noConfusion (show true=false from Eq.trans (Eq.symm v) f))
    obtain ⟨x,hx,u⟩ := (whole_law _ _ _).mp no i hi
    rw [only x hx u] at u
    exact ⟨i,hi,u,only⟩
  · rintro ⟨i,hi,_,only⟩
    refine ⟨i,hi,?_⟩
    intro x hx
    by_cases e : x=h
    · subst x;exact blank _ _ _
    · rw [visible h d i e]
      cases z : d i x
      · rfl
      · exact (e (only x hx z)).elim

private theorem peak_hidden (t h : Nat) (d : Menu) (i : Nat) :
    Peak t h d i h=OpenAt t h d i := by simp [Peak,sameN,selectBit]

private theorem peak_away {h x : Nat} (t : Nat) (d : Menu) (i : Nat) (hx : x≠h) :
    Peak t h d i x=d i x := by simp [Peak,sameN,selectBit,hx]

theorem peak_law : PeakLaw := by
  intro t m h d valid
  refine ⟨fun i _ _ _ ne => Eq.symm (peak_away _ _ i ne),?_,?_⟩
  · rintro ⟨i,_,a⟩
    have e : OpenAt t h d i=true := (open_law t h d i).mpr
      (fun x hx ne => Eq.trans (Eq.symm (peak_away t d i ne)) (a _ hx))
    have bad : Peak t h d i h=false := a h valid
    rw [peak_hidden,e] at bad
    contradiction
  · intro e same fail i x hi _hx a
    change Peak t h d i x=true at a
    by_cases v : x=h
    · subst x
      rw [peak_hidden] at a
      obtain ⟨j,hj,b⟩ := (whole_law _ _ _).mp fail i hi
      by_cases g : j=h
      · subst j;exact b
      · have q : d i j=false := (open_law _ _ _ _).mp a j hj g
        exact (Bool.noConfusion (show false=true from
          Eq.trans q.symm (Eq.trans (same _ _ hi hj g) b)))
    · rw [peak_away t d i v] at a
      exact Eq.trans (Eq.symm (same _ _ hi _hx v)) a

private theorem raised (h : Nat) (d : Menu) (b i x : Nat) (v : Miss d i x) :
    Miss (Raise h d b) i x := by
  change d i x=true at v
  simp [Miss,Raise,orB,v,eqB,lit]

private theorem agrees {i b : Nat} (a : i≠b) (h x : Nat) (d : Menu) :
    Raise h d (b+1) i x=Raise h d b i x := by
  by_cases y : i<b
  · simp [Raise,before,y,show i<b+1 by omega]
  · simp [Raise,before,y,show ¬ i<b+1 by omega]

private theorem forward (h : Nat) (d : Menu) (b i x : Nat)
    (v : Miss (Raise h d b) i x) : Miss (Raise h d (b+1)) i x := by
  by_cases y : i<b
  · simp [Miss,eqB,Raise,before,y,show i<b+1 by omega] at v ⊢
    exact v
  · have a : d i x=true := by simpa [Miss,Raise,before,y,eqB,lit,orB,andB] using v
    exact raised h d _ _ _ a

theorem step_law : StepLaw := by
  intro t m h d b r s hb u v
  refine ⟨compare_law _ _ _ _ _ _ (fun i x _ _ z => forward h d b i x z) u v,?_⟩
  obtain ⟨x,hx,z⟩ := (whole_law _ _ _).mp (no_quote u) b hb
  obtain ⟨_,_,lim⟩ := u
  obtain ⟨w,cover,_⟩ := v
  apply lim (s+1) (Prepend x w)
  intro i hi
  by_cases e : i=b
  · subst i
    exact ⟨0,show 0<s+1 by omega,hx,z⟩
  · obtain ⟨j,hj,l,f⟩ := cover i hi
    have first : Prepend x w (j+1)=w j := by simp [Prepend,choose,sameN,zero,minusOne,subtract,one]
    change Raise h d (b+1) i (w j)=true at f
    rw [agrees e] at f
    refine ⟨j+1,Nat.succ_lt_succ hj,?_⟩
    rw [first]
    exact ⟨l,f⟩

private theorem positive {t m d r} (hm : 0<m) (c : Cost t m d r) : 0<r := by
  have h := (bound_law _ _ _ _ c).2.2
  by_cases z : r=0
  · have e : m=0 := h.mp z
    omega
  · omega

private theorem dirty_raise {t m d k} (s : Cost t m d k) (h j : Nat) :
    ¬Whole t m (Raise h d j) := by
  apply (whole_law _ _ _).mpr
  intro i hi
  obtain ⟨x,hx,e⟩ := (whole_law _ _ _).mp (no_quote s) _ hi
  exact ⟨x,hx,raised h d _ _ _ e⟩

theorem fill_law : FillLaw := by
  intro t m h d s r ht c pos le
  change 0<r at pos
  change r≤s at le
  let Goal := ∃ b,b≤m ∧ Cost t m (Raise h d b) r
  have path : ∀ j,j≤m → Goal ∨ ∃ v, Cost t m (Raise h d j) v ∧ r≤v := by
    intro j
    induction j with
    | zero =>
      intro _
      have q : Raise h d 0=d := by funext i x;simp [Raise,before,orB,andB]
      exact Or.inr ⟨s,q.symm ▸ c,le⟩
    | succ j ih =>
      intro hlim
      rcases ih (by omega) with done|⟨v,p,lim⟩
      · exact Or.inl done
      by_cases z : r=v
      · subst v;exact Or.inl ⟨j,by omega,p⟩
      obtain ⟨u,a⟩ := (find_law _ _ _).mp (dirty_raise c h (j+1))
      have b : v≤u+1 := (step_law t m h d j v u hlim p a).2
      exact Or.inr ⟨u,a,by omega⟩
  rcases path m (Nat.le_refl _) with done|⟨v,p,lim⟩
  · exact done
  · have e : Exposes t m 1 (Raise h d m) (fun _ => h) := by
      intro i hi
      change i<m at hi
      exact ⟨0,show 0<1 by decide,ht,by simp [Miss,Raise,eqB,lit,orB,andB,before,hi,sameN]⟩
    have one : v≤1 := by obtain ⟨_,_,u⟩ := p;exact u _ _ e
    have eq : v=r := by omega
    subst v
    exact ⟨m,Nat.le_refl _,p⟩

private theorem away {x h : Nat} (d : Menu) (b i : Nat) (v : x≠h) :
    Raise h d b i x=d i x := by simp [Raise,orB,andB,sameN,v]

theorem interval_law : IntervalLaw := by
  intro t m h d ht hm
  obtain ⟨same,bad,least⟩ := peak_law t m h d ht
  obtain ⟨u,c⟩ := (find_law _ _ _).mp bad
  refine ⟨u,c,?_⟩
  intro r
  constructor
  · rintro ⟨e,a,p⟩
    exact ⟨positive hm p,compare_law _ _ _ _ _ _ (least e a (no_quote p)) c p⟩
  · rintro ⟨pos,le⟩
    obtain ⟨j,_,a⟩ := fill_law t m h (Peak t h d) u r ht c pos le
    refine ⟨_,?_,a⟩
    intro i x hi hx ne
    exact Eq.trans (same i x hi hx ne) (Eq.symm (away _ j i ne))

private theorem pub_cost {t m h d e s} (a : Same t m h d e)
    (c : Cost t m (Public h d) s) : Cost t m (Public h e) s := by
  have e1 := extends_from (m:=m) (t:=t) (d:=d) (e:=Public h e) (h:=h)
    (fun i x hi hx ne => Eq.trans (a _ _ hi hx ne) (Eq.symm (visible h e i ne)))
  have e2 := extends_from (m:=m) (t:=t) (d:=e) (e:=Public h d) (h:=h)
    (fun i x hi hx ne => Eq.trans (Eq.symm (a _ _ hi hx ne)) (Eq.symm (visible h d i ne)))
  obtain ⟨w,b,u⟩ := c
  exact ⟨w,enlarge e1 b,fun q v f => u q v (enlarge e2 f)⟩

private theorem omit_one {k h x : Nat} (a : x<k+1) (b : h<k+1) (ne : x≠h) :
    ∃ j,j<k ∧ Omit k h j=x := by
  by_cases e : x=k
  · exact ⟨h,by omega,by simp [Omit,choose,sameN,e]⟩
  · exact ⟨x,by omega,by simp [Omit,choose,sameN,ne]⟩

theorem stable_law : StableLaw := by
  intro t m h d s ht c
  have dirty := (whole_law _ _ _).mp (no_quote c)
  have ep : Extends t m (Public h d) (Peak t h d) :=
    extends_from (peak_law _ _ _ _ ht).1
  have back : Extends t m (Peak t h d) (Public h d) := by
    intro i x hi _ u
    change Peak t h d i x=true at u
    by_cases e : x=h
    · subst x
      rw [peak_hidden] at u
      obtain ⟨a,ha,f⟩ := dirty i hi
      exact Bool.noConfusion (show true=false from
        Eq.trans (Eq.symm f) ((clean_iff _ _).mp u a ha))
    · rw [peak_away _ _ _ e] at u
      exact Eq.trans (visible h d i e) u
  obtain ⟨w,b,z⟩ := c
  refine ⟨?_,w,enlarge ep b,fun q v f => z q v (enlarge back f)⟩
  cases t with
  | zero => exact (Nat.not_lt_zero _ ht).elim
  | succ k =>
    have cert : Exposes (k+1) m k (Public h d) (Omit k h) := by
      intro i hi
      obtain ⟨x,hx,u⟩ := dirty _ hi
      have f : x≠h := by
        intro a
        subst x
        exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm u) (blank _ _ _))
      obtain ⟨j,hj,e⟩ := omit_one hx ht f
      refine ⟨j,hj,?_⟩
      rw [e]
      exact ⟨hx,u⟩
    exact Nat.lt_succ_of_le (z _ _ cert)

private theorem fan_flag {x : Nat} (s i : Nat) :
    Miss (Public zero (Fan s)) i x ↔ x=min i (s-1)+1 := by
  change Public 0 (Fan s) i x=true ↔ _
  by_cases u : x=0
  · subst x;simp [blank]
  · rw [visible 0 _ _ u]
    change decide (x=min i (s-1)+1)=true ↔ _
    simp

theorem fan_law : FanLaw := by
  intro t m s pos hm ht
  change 0<s at pos
  change s≤m at hm
  change s<t at ht
  let d := Public zero (Fan s)
  have sep : Apart t s d := by
    intro i j x hi hj _ a b
    change i<s at hi
    change j<s at hj
    have u := (fan_flag s i).mp a
    have v := (fan_flag s j).mp b
    change i=j
    omega
  refine ⟨fun a => a+1,?_,?_⟩
  · intro i _
    exact ⟨min i (s-1),show min i (s-1)<s by omega,
      show min i (s-1)+1<t by omega,(fan_flag s i).mpr rfl⟩
  · intro q w e
    by_cases a : q<s
    · obtain ⟨i,hi,f⟩ := disjoint_law t s q d a sep w
      obtain ⟨b,hb,x,u⟩ := e i (Nat.lt_of_lt_of_le hi hm)
      exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm u) (f _ hb x))
    · exact Nat.le_of_not_gt a

theorem travel_law : TravelLaw := by
  intro t m r s hm
  constructor
  · rintro ⟨d,x,y⟩
    have gt := positive hm x
    have bt : r≤t := (bound_law t m d r x).1
    have ht : zero<t := Nat.lt_of_lt_of_le gt bt
    have e : Extends t m (Public zero d) d :=
      extends_from (h:=zero) (fun _ _ _ _ _ => rfl)
    exact ⟨gt,compare_law _ _ _ _ _ _ e y x,(bound_law _ _ _ _ y).2.1,
      (stable_law _ _ _ _ _ ht y).1⟩
  · rintro ⟨pos,le,h,ht⟩
    have a : 0<s := Nat.lt_of_lt_of_le pos le
    have c := fan_law t m s a h ht
    have y : 0<t := Nat.lt_trans a ht
    have e := (stable_law _ _ _ _ _ y c).2
    obtain ⟨j,_,p⟩ := fill_law t m zero _ _ _ y e pos le
    refine ⟨_,p,pub_cost ?_ c⟩
    intro i z _ _ nz
    exact Eq.symm ((away _ j i nz).trans (peak_away t (Fan s) i nz))

theorem empty_law : EmptyLaw := by
  intro t d
  exact ⟨id,(Shortest.empty_law _ _ _ _).mpr rfl⟩

end Withheld
