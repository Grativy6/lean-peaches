import Redactions

/-! Preserve whether a view has a match without assuming identical
    witnesses. Group membership is supplied separately from the prices. -/
namespace KeepQuotes
open RunNames LineItems Shortest Withheld Redactions

def Grouped : Nat → Nat → Nat → View → Menu → Prop :=
fun t h m g e => allN (fun i => allN (fun j => allN (fun x =>
  implies (ltN i m) (implies (ltN j m) (implies (eqN (g i) (g j))
    (implies (leN t x) (implies (ltN x (addN t h)) (eqB (e i x) (e j x)))))))))

def InScope : Nat → Nat → Nat → Menu → View → Menu → Prop :=
fun t h m d g e => both (Agrees t m d e) (Grouped t h m g e)

def Serves : Nat → Menu → View → Nat → Nat → Prop :=
fun t d g i j => both (eqN (g i) (g j))
  (allN (fun x => implies (ltN x t) (implies (eqB (d i x) off) (eqB (d j x) off))))

def Has : Nat → Nat → Nat → Menu → View → Prop :=
fun u m k d w => someN (fun i => both (ltN i m) (FitsView u k d w i))

def Sound : Nat → Nat → Nat → Menu → View → Nat → View → Prop :=
fun t h m d g r f => both (Fits r m f) (allMenu (fun e => implies (InScope t h m d g e)
  (allN (fun k => allMap (fun w => iffP (Has (addN t h) m k e w)
    (Has (addN t h) r k (Pull f e) w))))))

def Covers : Nat → Nat → Menu → View → Nat → View → Prop :=
fun t m d g r f => allN (fun i => implies (ltN i m)
  (someN (fun j => both (ltN j r) (Serves t d g i (f j)))))

def Tight : Nat → Menu → View → Nat → View → Prop :=
fun t d g r f => allN (fun a => allN (fun b =>
  implies (ltN a r) (implies (ltN b r)
    (implies (Serves t d g (f a) (f b)) (eqN a b)))))

def Smallest : Nat → Nat → Nat → Menu → View → Nat → View → Prop :=
fun t h m d g r f => both (Sound t h m d g r f)
  (allN (fun s => allMap (fun p => implies (Sound t h m d g s p) (leN r s))))

def Screen : Nat → Menu → View → Nat → Menu :=
fun t d g i j x => selectBit (before x t) (d j x) (notB (sameN (g i) (g j)))

def Probe : Nat → Menu → Nat → View :=
fun t d i x => choose (andB (before x t) (notB (d i x))) x t

def Discard : Nat → View → Nat → View :=
fun k f a b => f (Omit k a b)

def ChainLaw : Prop :=
allN (fun t => allMenu (fun d => allMap (fun g => allN (fun i => allN (fun j => allN (fun l =>
  implies (Serves t d g i j) (implies (Serves t d g j l) (Serves t d g i l))))))))

def TransferLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g =>
  allMenu (fun e => allN (fun i => allN (fun j => allN (fun k => allMap (fun w =>
    implies (InScope t h m d g e) (implies (ltN i m) (implies (ltN j m)
      (implies (Serves t d g i j) (implies (FitsView (addN t h) k e w i)
        (FitsView (addN t h) k e w j)))))))))))))))

def ScreenLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun i =>
  InScope t h m d g (Screen t d g i)))))))

def ProbeLaw : Prop :=
allN (fun t => allN (fun h => allMenu (fun d => allMap (fun g => allN (fun i => allN (fun j =>
  implies (ltN zero h)
    (iffP (FitsView (addN t h) (successor t) (Screen t d g i) (Probe t d i) j)
      (Serves t d g i j))))))))

def GapLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => allN (fun i =>
    implies (ltN zero h) (implies (ltN i m)
      (implies (allN (fun j => implies (ltN j r) (deny (Serves t d g i (f j)))))
        (both (Has (addN t h) m (successor t) (Screen t d g i) (Probe t d i))
          (deny (Has (addN t h) r (successor t) (Pull f (Screen t d g i)) (Probe t d i))))))))))))))

def ExactLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => implies (ltN zero h)
    (iffP (Sound t h m d g r f)
      (both (Fits r m f) (Covers t m d g r f))))))))))

def CostsLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => allMenu (fun e => allN (fun k =>
    implies (Sound t h m d g r f) (implies (InScope t h m d g e)
      (iffP (Cost (addN t h) m e k) (Cost (addN t h) r (Pull f e) k))))))))))))

def ExchangeLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => allN (fun s => allMap (fun p =>
    implies (Fits r m f) (implies (Fits s m p) (implies (Covers t m d g r f)
      (implies (Tight t d g r f) (implies (Covers t m d g s p)
        (allN (fun a => implies (ltN a r) (someN (fun b => both (ltN b s)
          (both (Serves t d g (f a) (p b)) (Serves t d g (p b) (f a)))))))))))))))))))

def BudgetLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => allN (fun s => allMap (fun p =>
    implies (Fits r m f) (implies (Covers t m d g r f) (implies (Tight t d g r f)
      (implies (Fits s m p) (implies (Covers t m d g s p) (leN r s)))))))))))))

def DiscardLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun k =>
  allMap (fun f => allN (fun a => allN (fun b =>
    implies (Fits (successor k) m f) (implies (Covers t m d g (successor k) f)
      (implies (ltN a (successor k)) (implies (ltN b (successor k)) (implies (neN a b)
        (implies (Serves t d g (f a) (f b))
          (both (Fits k m (Discard k f a)) (Covers t m d g k (Discard k f a))))))))))))))))

def PriceLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g =>
  allN (fun r => allMap (fun f => implies (ltN zero h)
    (iffP (Smallest t h m d g r f)
      (both (Fits r m f) (both (Covers t m d g r f) (Tight t d g r f)))))))))))

def StillLaw : Prop :=
allN (fun t => allN (fun h => allN (fun h2 => allN (fun m => allMenu (fun d =>
  allMap (fun g => allN (fun r => allMap (fun f => implies (ltN zero h) (implies (ltN zero h2)
    (iffP (Smallest t h m d g r f) (Smallest t h2 m d g r f)))))))))))

private theorem self_serves (t : Nat) (d : Menu) (g : View) (i : Nat) : Serves t d g i i :=
  ⟨rfl,fun _ _ h => h⟩

theorem chain_law : ChainLaw := by
  intro t d g i j l u v
  exact ⟨Eq.trans u.1 v.1,fun x hx e => v.2 x hx (u.2 x hx e)⟩

theorem transfer_law : TransferLaw := by
  rintro t h m d g e i j k w ⟨front,link⟩ hi hj serves row a ha valid
  have old := row _ ha valid
  by_cases hx : w a<t
  · have p := serves.2 _ hx (Eq.trans (front _ _ hi hx) old)
    exact Eq.trans (Eq.symm (front _ _ hj hx)) p
  · exact Eq.trans (Eq.symm (link _ _ _ hi hj serves.1 (Nat.le_of_not_gt hx) valid)) old

private theorem front_flag {t x : Nat} (d : Menu) (g : View) (i j : Nat) (hx : x<t) :
    Screen t d g i j x=d j x := by simp [Screen,selectBit,before,hx]

private theorem last_flag {t x : Nat} (d : Menu) (g : View) (i j : Nat) (hx : t≤x) :
    Screen t d g i j x=notB (sameN (g i) (g j)) := by
  simp [Screen,selectBit,before,Nat.not_lt_of_ge hx]

theorem screen_law : ScreenLaw := by
  intro t h m d g i
  constructor
  · exact fun j x _ hx => Eq.symm (front_flag d g i j hx)
  · intro j l x _ _ eq hx _
    change g j=g l at eq
    change Screen t d g i j x=Screen t d g i l x
    rw [last_flag _ _ _ _ hx,last_flag _ _ _ _ hx,eq]

private theorem probe_end (t : Nat) (d : Menu) (i : Nat) : Probe t d i t=t := by
  simp [Probe,choose,before,andB]

private theorem probe_pick {t : Nat} {d : Menu} {i x : Nat} (a : x<t) (b : d i x=false) :
    Probe t d i x=x := by simp [Probe,choose,before,andB,notB,a,b]

theorem probe_law : ProbeLaw := by
  intro t h d g i j hh
  have th : t<t+h := Nat.lt_add_of_pos_right hh
  constructor
  · intro v
    have last := v t (Nat.lt_succ_self _) ((probe_end t d i).symm ▸ th)
    rw [probe_end,last_flag d g i j (Nat.le_refl _)] at last
    constructor
    · by_cases a : g i=g j
      · exact a
      · simp [notB,sameN,a,off,eqB] at last
    · intro x hx b
      have p := probe_pick (d:=d) (i:=i) hx b
      have lt : Probe t d i x<t+h := by rw [p];exact Nat.lt_trans hx th
      have e := v _ (Nat.lt_succ_of_lt hx) lt
      rwa [p,front_flag _ _ _ _ hx] at e
  · intro u x _ _
    by_cases a : x<t ∧ d i x=false
    · rw [probe_pick a.1 a.2,front_flag d g i j a.1]
      exact u.2 x a.1 a.2
    · have p : Probe t d i x=t := by
        by_cases z : x<t
        · have s : d i x≠false := fun v => a ⟨z,v⟩
          simp [Probe,choose,before,notB,andB,z,s]
        · simp [Probe,choose,before,notB,andB,z]
      rw [p,last_flag d g i j (Nat.le_refl _)]
      simp [eqB,notB,sameN,off,show g i=g j from u.1]

theorem gap_law : GapLaw := by
  intro t h m d g r f i hh hi lost
  constructor
  · exact ⟨i,hi,(probe_law _ _ _ _ _ _ hh).mpr (self_serves _ _ _ _)⟩
  · rintro ⟨j,hj,e⟩
    exact lost j hj ((probe_law t h d g i (f j) hh).mp e)

theorem exact_law : ExactLaw := by
  intro t h m d g r f hh
  constructor
  · rintro ⟨range,equiv⟩
    refine ⟨range,?_⟩
    intro i hi
    have a : Has (t+h) m (t+1) (Screen t d g i) (Probe t d i) :=
      ⟨i,hi,(probe_law _ _ _ _ _ _ hh).mpr (self_serves _ _ _ _)⟩
    obtain ⟨j,hj,e⟩ := (equiv _ (screen_law _ _ _ _ _ _) _ _).mp a
    exact ⟨j,hj,(probe_law t h d g i (f j) hh).mp e⟩
  · rintro ⟨range,cover⟩
    refine ⟨range,?_⟩
    intro e ad k w
    constructor
    · rintro ⟨i,hi,good⟩
      obtain ⟨j,hj,z⟩ := cover _ hi
      exact ⟨j,hj,transfer_law t h m d g e i (f j) k w ad hi (range _ hj) z good⟩
    · rintro ⟨j,hj,good⟩
      exact ⟨f j,range _ hj,good⟩

theorem costs_law : CostsLaw := by
  intro t h m d g r f e k sound a
  have same : ∀ q w,Exposes (t+h) m q e w ↔ Exposes (t+h) r q (Pull f e) w := by
    intro q w
    have test := sound.2 e a q w
    constructor
    · intro x
      exact (view_law _ _ _ _ _).mp fun v => (view_law _ _ _ _ _).mpr x (test.mpr v)
    · intro x
      exact (view_law _ _ _ _ _).mp fun v => (view_law _ _ _ _ _).mpr x (test.mp v)
  constructor
  · rintro ⟨w,b,lim⟩
    exact ⟨w,(same k w).mp b,fun q u z => lim q u ((same q u).mpr z)⟩
  · rintro ⟨w,b,lim⟩
    exact ⟨w,(same k w).mpr b,fun q u z => lim q u ((same q u).mp z)⟩

theorem exchange_law : ExchangeLaw := by
  intro t m d g r f s p fit fit2 cover tight cover2 a ha
  obtain ⟨b,hb,sup⟩ := cover2 (f a) (fit _ ha)
  obtain ⟨j,hj,sup2⟩ := cover (p b) (fit2 _ hb)
  have z : a=j := tight a j ha hj (chain_law _ _ _ _ _ _ sup sup2)
  subst j
  exact ⟨b,hb,sup,sup2⟩

private theorem choices {r : Nat} {p : Nat → Nat → Prop}
    (h : ∀ j,j<r → ∃ x,p j x) : ∃ f : View, ∀ j,j<r → p j (f j) := by
  induction r with
  | zero => exact ⟨id,fun _ u => (Nat.not_lt_zero _ u).elim⟩
  | succ r ih =>
    obtain ⟨g,a⟩ := ih (fun j e => h j (Nat.lt_succ_of_lt e))
    obtain ⟨x,b⟩ := h r (Nat.lt_succ_self r)
    refine ⟨fun j => if j=r then x else g j,?_⟩
    intro j hj
    by_cases eq : j=r
    · subst j;simpa using b
    · simpa [eq] using a j (by omega)

theorem budget_law : BudgetLaw := by
  intro t m d g r f s p range cover tight other bigger
  obtain ⟨name,v⟩ := choices (r:=r)
    (p:=fun a b => b<s ∧ Serves t d g (f a) (p b) ∧ Serves t d g (p b) (f a))
    (exchange_law t m d g r f s p range other cover tight bigger)
  apply (capacity_law _ _).mp
  refine ⟨name,fun a ha => (v a ha).1,(label_law _ _).mpr ?_⟩
  intro a b ha hb e
  have sup := (v a ha).2.1
  rw [show name a=name b from e] at sup
  exact tight a b ha hb (chain_law _ _ _ _ _ _ sup (v b hb).2.2)

private theorem keep_other {k a i : Nat} (f : View)
    (ha : a<k+1) (hi : i<k+1) (ne : i≠a) :
    ∃ j,j<k ∧ Discard k f a j=f i := by
  by_cases x : i=k
  · exact ⟨a,by omega,by simp [Discard,Omit,choose,sameN,x]⟩
  · exact ⟨i,by omega,by simp [Discard,Omit,choose,sameN,ne]⟩

theorem discard_law : DiscardLaw := by
  intro t m d g k f a b range cover ha hb ne dup
  constructor
  · intro i hi
    apply range
    change Omit k a i<k+1
    change i<k at hi
    by_cases q : i=a
    · simp [Omit,choose,sameN,q]
    · simpa [Omit,choose,sameN,q] using Nat.lt_succ_of_lt hi
  · intro i hi
    obtain ⟨p,hp,sup⟩ := cover i hi
    by_cases e : p=a
    · subst p
      obtain ⟨j,hj,u⟩ := keep_other f ha hb (Ne.symm ne)
      refine ⟨j,hj,?_⟩
      rw [u]
      exact chain_law _ _ _ _ _ _ sup dup
    · obtain ⟨j,hj,u⟩ := keep_other f ha hp e
      refine ⟨j,hj,?_⟩
      rw [u]
      exact sup

theorem price_law : PriceLaw := by
  intro t h m d g r f hh
  constructor
  · rintro ⟨ok,lim⟩
    obtain ⟨fit,c⟩ := (exact_law _ _ _ _ _ _ _ hh).mp ok
    refine ⟨fit,c,?_⟩
    intro a b ha hb serve
    by_cases e : a=b
    · exact e
    cases r with
    | zero => exact (Nat.not_lt_zero _ ha).elim
    | succ k =>
      have smaller := (exact_law t h m d g k _ hh).mpr
        (discard_law _ _ _ _ _ _ _ _ fit c ha hb e serve)
      exact (Nat.not_succ_le_self k (lim _ _ smaller)).elim
  · rintro ⟨fit,c,ti⟩
    refine ⟨(exact_law t h m d g r f hh).mpr ⟨fit,c⟩,?_⟩
    intro s p ok
    obtain ⟨range,other⟩ := (exact_law _ _ _ _ _ _ _ hh).mp ok
    exact budget_law t m d g r f s p fit c ti range other

theorem still_law : StillLaw := by
  intro t h j m d g r f a b
  exact (price_law t h m d g r f a).trans (price_law t j m d g r f b).symm

end KeepQuotes
