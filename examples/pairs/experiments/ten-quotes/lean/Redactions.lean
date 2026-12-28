import Withheld

/-! Keep the visible rows fixed. Count remaining disagreement witnesses
    over every possible filling of a positive block of withheld items. -/
namespace Redactions
open RunNames LineItems Shortest Withheld

def Agrees : Nat → Nat → Menu → Menu → Prop :=
fun t m d e => allN (fun i => allN (fun x => implies (ltN i m)
  (implies (ltN x t) (eqB (d i x) (e i x)))))

def Attains : Nat → Nat → Nat → Menu → Nat → Prop :=
fun t h m d k => someMenu (fun e =>
  both (Agrees t m d e) (Cost (addN t h) m e k))

def CouldMatch : Nat → Nat → Nat → Menu → Prop :=
fun t h m d => someMenu (fun e =>
  both (Agrees t m d e) (Whole (addN t h) m e))

def Survivors : Nat → Nat → Nat → Menu → Prop :=
fun t a z d => allN (fun i => allN (fun x => implies (leN a i)
  (implies (ltN i (addN a z)) (implies (ltN x t) (eqB (d i x) off)))))

def Ceiling : Nat → Nat → Nat → Nat :=
fun u h z => addN u (least h z)

def Worst : Nat → Nat → Nat → Menu → Menu :=
fun t h a d i x => selectBit (before x t) (d i x)
  (andB (notB (before i a)) (sameN x (addN t (least (subtract i a) (minusOne h)))))

def Combine : Nat → View → View → View :=
fun u w f b => choose (before b u) (w b) (f (subtract b u))

def Contains : Nat → Nat → Nat → View → Prop :=
fun t s k w => allN (fun j => implies (ltN j s)
  (someN (fun b => both (ltN b k) (eqN (w b) (addN t j)))))

def Indexing : Nat → View → View → Prop :=
fun m f g => allN (fun i => implies (ltN i m)
  (both (ltN (f i) m) (both (ltN (g i) m)
    (both (eqN (g (f i)) i) (eqN (f (g i)) i)))))

def Pull : View → Menu → Menu :=
fun f d i x => d (f i) x

def Report : Nat → Nat → Menu → Nat → Nat → Prop :=
fun t m d u z => allN (fun h => implies (ltN zero h)
  (both (iffP (CouldMatch t h m d) (ltN zero z))
    (allN (fun k => iffP (Attains t h m d k)
      (both (ltN zero k) (leN k (Ceiling u h z)))))))

def ReduceLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun u => allN (fun s =>
  allN (fun k => allMap (fun w => implies (Cost t m d u)
    (implies (Exposes t m k d w) (implies (Contains t s k w) (leN (addN u s) k))))))))))

def UpperLaw : Prop :=
allN (fun t => allN (fun h => allN (fun a => allN (fun z => allMenu (fun d =>
  allN (fun u => allMenu (fun e => allN (fun k =>
    implies (Cost t a d u) (implies (Survivors t a z d) (implies (Agrees t (addN a z) d e)
      (implies (Cost (addN t h) (addN a z) e k) (leN k (Ceiling u h z)))))))))))))

def WorstLaw : Prop :=
allN (fun t => allN (fun h => allN (fun a => allN (fun z => allMenu (fun d => allN (fun u =>
  implies (ltN zero h) (implies (Cost t a d u) (implies (Survivors t a z d)
    (both (Agrees t (addN a z) d (Worst t h a d))
      (Cost (addN t h) (addN a z) (Worst t h a d) (Ceiling u h z)))))))))))

def MatchLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  iffP (CouldMatch t h m d) (Whole t m d)))))

def TailLaw : Prop :=
allN (fun t => allN (fun a => allN (fun z => allMenu (fun d => allN (fun u =>
  implies (Cost t a d u) (implies (Survivors t a z d)
    (iffP (Whole t (addN a z) d) (ltN zero z))))))))

def RangeLaw : Prop :=
allN (fun t => allN (fun a => allN (fun z => allMenu (fun d => allN (fun u =>
  implies (ltN zero (addN a z)) (implies (Cost t a d u) (implies (Survivors t a z d)
    (Report t (addN a z) d u z))))))))

def ReorderLaw : Prop :=
allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allMenu (fun d => allN (fun k =>
  implies (Indexing m f g) (iffP (Cost t m (Pull f d) k) (Cost t m d k))))))))

def MenuLaw : Prop :=
allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allMenu (fun d => allN (fun u =>
  allN (fun z => implies (Indexing m f g)
    (iffP (Report t m (Pull f d) u z) (Report t m d u z)))))))))

def IssueLaw : Prop :=
allN (fun t => allN (fun a => allN (fun z => allMap (fun f => allMap (fun g =>
  allMenu (fun d => allN (fun u => implies (ltN zero (addN a z))
    (implies (Indexing (addN a z) f g) (implies (Cost t a (Pull f d) u)
      (implies (Survivors t a z (Pull f d)) (Report t (addN a z) d u z)))))))))))

def StopLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun u => allN (fun z =>
  allN (fun h => allN (fun j => allN (fun k => implies (Report t m d u z)
    (implies (ltN zero h) (implies (ltN zero j) (implies (leN z h) (implies (leN z j)
      (iffP (Attains t h m d k) (Attains t j m d k))))))))))))))

def GrowLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun u => allN (fun z =>
  allN (fun h => implies (Report t m d u z) (implies (ltN zero h) (implies (ltN h z)
    (both (Attains t (successor h) m d (successor (Ceiling u h z)))
      (deny (Attains t h m d (successor (Ceiling u h z)))))))))))))

def NoHiddenLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun u =>
  iffP (Attains t zero m d u) (Cost t m d u)))))

def EmptyLaw : Prop :=
allN (fun t => allN (fun h => allMenu (fun d =>
  both (deny (CouldMatch t h zero d)) (allN (fun k => iffP (Attains t h zero d k) (eqN k zero))))))

private theorem drop_slot {k b j : Nat} (w : View)
    (hb : b<k+1) (hj : j<k+1) (ne : j≠b) :
    ∃ c,c<k ∧ Delete k w b c=w j := by
  by_cases x : j=k
  · exact ⟨b,by omega,by simp [Delete,Omit,choose,sameN,x]⟩
  · exact ⟨j,by omega,by simp [Delete,Omit,choose,sameN,ne]⟩

theorem reduce_law : ReduceLaw := by
  intro t m d u s k w price
  induction s generalizing k w with
  | zero =>
    intro hit _
    obtain ⟨_,_,min⟩ := price
    exact min k w hit
  | succ s ih =>
    intro hit tail
    obtain ⟨b,hb,e⟩ := tail s (Nat.lt_succ_self _)
    change w b=t+s at e
    cases k with
    | zero => exact (Nat.not_lt_zero _ hb).elim
    | succ k =>
      have x : Exposes t m k d (Delete k w b) := by
        intro i hi
        obtain ⟨j,hj,lt,miss⟩ := hit i hi
        have ne : j≠b := by
          change w j<t at lt
          intro y
          subst j
          omega
        obtain ⟨c,hc,a⟩ := drop_slot w hb hj ne
        refine ⟨c,hc,?_⟩
        rw [a]
        exact ⟨lt,miss⟩
      have y : Contains t s k (Delete k w b) := by
        intro j hj
        obtain ⟨l,hl,p⟩ := tail j (Nat.lt_succ_of_lt hj)
        change w l=t+j at p
        have ne : l≠b := by
          change j<s at hj
          intro eq
          subst l;omega
        obtain ⟨c,hc,a⟩ := drop_slot w hb hl ne
        exact ⟨c,hc,Eq.trans a p⟩
      exact Nat.succ_le_succ (ih _ _ x y)

private theorem combine_left (u : Nat) (w f : View) {b : Nat} (hb : b<u) :
    Combine u w f b=w b := by simp [Combine,choose,before,hb]
private theorem combine_right (u : Nat) (w f : View) (b : Nat) :
    Combine u w f (u+b)=f b := by
  have h : ¬ u+b<u := by omega
  simp [Combine,choose,before,h,subtract]

private theorem selected {r : Nat} {p : Nat → Nat → Prop}
    (h : ∀ j,j<r → ∃ x,p j x) : ∃ f : View, ∀ j,j<r → p j (f j) := by
  induction r with
  | zero => exact ⟨id,fun _ u => (Nat.not_lt_zero _ u).elim⟩
  | succ r ih =>
    obtain ⟨g,a⟩ := ih (fun j e => h j (Nat.lt_succ_of_lt e))
    obtain ⟨x,b⟩ := h r (Nat.lt_succ_self r)
    refine ⟨fun k => if k=r then x else g k,?_⟩
    intro k hk
    by_cases eq : k=r
    · subst k;simpa using b
    · simpa [eq] using a k (by omega)

private theorem hidden_hits {t h a z : Nat} {d e : Menu}
    (s : Survivors t a z d) (same : Agrees t (a+z) d e)
    (dirty : Dirty (t+h) (a+z) e) :
    ∃ f : View,∀ j,j<z → t≤f j ∧ f j<t+h ∧ Miss e (a+j) (f j) := by
  apply selected (r:=z) (p:=fun j x => t≤x ∧ x<t+h ∧ Miss e (a+j) x)
  intro j hj
  have u : a+j<a+z := by omega
  obtain ⟨x,hx,v⟩ := dirty _ u
  refine ⟨x,?_,hx,v⟩
  by_cases lt : x<t
  · have f : d (a+j) x=false := s _ _ (Nat.le_add_right _ _) u lt
    exact Bool.noConfusion (show false=true from Eq.trans f.symm (Eq.trans (same _ _ u lt) v))
  · omega

theorem upper_law : UpperLaw := by
  intro t h a z d u e k pu ok same pk
  have dirty := (whole_law _ _ _).mp ((find_law _ _ _).mpr ⟨k,pk⟩)
  obtain ⟨f,valid⟩ := hidden_hits (h:=h) ok same dirty
  obtain ⟨w,cert,_⟩ := pu
  obtain ⟨_,_,lim⟩ := pk
  let v := fun b => if h≤z then t+b else f b
  apply lim (u+min h z) (Combine u w v)
  intro i hi
  change i<a+z at hi
  by_cases p : i<a
  · obtain ⟨b,hb,ht,miss⟩ := cert _ p
    refine ⟨b,Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _),?_⟩
    rw [combine_left _ _ _ hb]
    exact ⟨Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _), Eq.trans (Eq.symm (same i _ hi ht)) miss⟩
  · let j := i-a
    have jz : j<z := by unfold j;omega
    have ij : a+j=i := by unfold j;omega
    obtain ⟨l,r,m⟩ := valid j jz
    rw [ij] at m
    by_cases e1 : h≤z
    · refine ⟨u+(f j-t),show u+(f j-t)<u+min h z by omega,?_⟩
      rw [combine_right,show v (f j-t)=f j from by simp [v,e1];omega]
      exact ⟨r,m⟩
    · refine ⟨u+j,show u+j<u+min h z by omega,?_⟩
      rw [combine_right,show v j=f j from by simp [v,e1]]
      exact ⟨r,m⟩

private theorem worst_in {x t : Nat} (h a : Nat) (d : Menu) (i : Nat) (hx : x<t) :
    Worst t h a d i x=d i x := by simp [Worst,selectBit,before,hx]

private theorem worst_first {i a : Nat} {x t : Nat} (h : Nat) (d : Menu)
    (hi : i<a) (hx : t≤x) : Worst t h a d i x=false := by
  simp [Worst,selectBit,before,Nat.not_lt_of_ge hx,hi,andB,notB]

private theorem worst_late {i a : Nat} {x t : Nat} (h : Nat) (d : Menu)
    (hi : a≤i) (hx : t≤x) :
    Miss (Worst t h a d) i x ↔ x=t+min (i-a) (h-1) := by
  have q : ¬x<t := by omega
  have f : ¬i<a := by omega
  by_cases eq : x=t+min (i-a) (h-1) <;>
    simp [Miss,Worst,selectBit,before,q,f,andB,notB,sameN,addN,least,minusOne,
      subtract,one,eq,eqB,lit]

theorem worst_law : WorstLaw := by
  intro t h a z d u hh c fixed
  change 0<h at hh
  have same : Agrees t (a+z) d (Worst t h a d) :=
    fun i _ _ hx => Eq.symm (worst_in h a d i hx)
  have dirty : Dirty (t+h) (a+z) (Worst t h a d) := by
    intro i hi
    by_cases q : i<a
    · obtain ⟨x,hx,v⟩ := (whole_law _ _ _).mp ((find_law _ _ _).mpr ⟨u,c⟩) _ q
      exact ⟨x,Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _),Eq.trans (worst_in h a d i hx) v⟩
    · let x:=t+min (i-a) (h-1)
      exact ⟨x,show x<t+h by unfold x;omega,
        (worst_late h d (Nat.le_of_not_gt q) (show t≤x by unfold x;omega)).mpr rfl⟩
  obtain ⟨k,v⟩ := (find_law _ _ _).mp ((whole_law _ _ _).mpr dirty)
  have bound := upper_law t h a z d u _ k c fixed same v
  have p : Ceiling u h z ≤ k := by
    obtain ⟨w,e,_⟩ := v
    apply reduce_law _ _ _ _ (min h z) k w c
    · intro i hi
      obtain ⟨b,hb,_,x⟩ := e i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
      have lt : w b<t := by
        by_cases l : w b<t
        · exact l
        · exact Bool.noConfusion (show true=false from
            Eq.trans (Eq.symm x) (worst_first h d hi (by omega)))
      exact ⟨b,hb,lt,Eq.trans (Eq.symm (worst_in h a d i lt)) x⟩
    · intro j hj
      change j<min h z at hj
      have hi : a+j<a+z := by omega
      obtain ⟨b,hb,_,v⟩ := e (a+j) hi
      have l : t≤w b := by
        by_cases lt : w b<t
        · have f : d (a+j) (w b)=false := fixed _ _ (Nat.le_add_right _ _) hi lt
          exact Bool.noConfusion (show true=false from
            Eq.trans (Eq.symm v) (Eq.trans (worst_in _ _ _ _ lt) f))
        · omega
      have l1 := (worst_late h d (Nat.le_add_right a j) l).mp v
      exact ⟨b,hb,show w b=t+j by omega⟩
  have eq : k=Ceiling u h z := Nat.le_antisymm bound p
  exact ⟨same,eq ▸ v⟩

theorem match_law : MatchLaw := by
  intro t h m d
  constructor
  · rintro ⟨e,s,i,hi,v⟩
    exact ⟨i,hi,fun x hx => Eq.trans (s i _ hi hx)
      (v x (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)))⟩
  · rintro ⟨i,hi,v⟩
    let e : Menu := fun j x => if x<t then d j x else false
    refine ⟨e,?_,i,hi,?_⟩
    · intro j x _ hx
      change x<t at hx
      simp [e,hx,eqB]
    · intro x _
      by_cases a : x<t
      · exact Eq.trans (show e i x=d i x by simp [e,a]) (v x a)
      · simp [e,a,eqB,off]

theorem tail_law : TailLaw := by
  intro t a z d u c s
  constructor
  · rintro ⟨i,hi,f⟩
    change i<a+z at hi
    by_cases h : i<a
    · exact (((find_law t a d).mpr ⟨u,c⟩) ⟨i,h,f⟩).elim
    · change 0<z;omega
  · intro b
    change 0<z at b
    have h : a<a+z := by omega
    exact ⟨a,h,fun x hx => s _ _ (Nat.le_refl a) h hx⟩

theorem range_law : RangeLaw := by
  intro t a z d u pos c s h hh
  refine ⟨(match_law _ _ _ _).trans (tail_law _ _ _ _ _ c s),?_⟩
  intro k
  constructor
  · rintro ⟨e,same,price⟩
    have v := (bound_law (t+h) (a+z) e k price).2.2
    have p : 0<k := by
      change 0<a+z at pos
      by_cases bad : k=0
      · have q : a+z=0 := v.mp bad
        omega
      · omega
    exact ⟨p,upper_law _ _ _ _ _ _ _ _ c s same price⟩
  · rintro ⟨p,l⟩
    have gt : t<t+h := Nat.lt_add_of_pos_right hh
    obtain ⟨e,maximal⟩ := worst_law t h a z d u hh c s
    obtain ⟨b,_,x⟩ := fill_law _ _ _ _ _ _ gt maximal p l
    refine ⟨_,?_,x⟩
    intro i j hi hj
    change j<t at hj
    have data : Worst t h a d i j=d i j := Eq.symm (e i j hi hj)
    simp [Raise,orB,andB,sameN,Nat.ne_of_lt hj,data,eqB]

private theorem back {m : Nat} {f g : View}
    (a : Indexing m f g) : Indexing m g f := by
  intro i hi
  obtain ⟨u,v,q,r⟩ := a i hi
  exact ⟨v,u,r,q⟩

private theorem reindexed {t m k : Nat} {d : Menu} {f g w : View}
    (a : Indexing m f g) : Exposes t m k (Pull f d) w ↔ Exposes t m k d w := by
  constructor
  · intro e i hi
    obtain ⟨_,v,_,r⟩ := a i hi
    obtain ⟨j,hj,y,b⟩ := e _ v
    change d (f (g i)) (w j)=true at b
    rw [show f (g i)=i from r] at b
    exact ⟨j,hj,y,b⟩
  · intro e i hi
    obtain ⟨j,hj,y,b⟩ := e _ (a i hi).1
    exact ⟨j,hj,y,b⟩

theorem reorder_law : ReorderLaw := by
  intro t m f g d k a
  constructor
  · rintro ⟨w,v,q⟩
    exact ⟨w,(reindexed a).mp v,fun r x e => q r x ((reindexed a).mpr e)⟩
  · rintro ⟨w,v,q⟩
    exact ⟨w,(reindexed a).mpr v,fun r x e => q r x ((reindexed a).mp e)⟩

private theorem revive {t h m k d f g} (a : Indexing m f g) :
    Attains t h m (Pull f d) k ↔ Attains t h m d k := by
  constructor
  · rintro ⟨e,b,q⟩
    refine ⟨Pull g e,?_,(reorder_law _ _ _ _ _ _ (back a)).mpr q⟩
    intro i x hi hx
    have eq : f (g i)=i := (a i hi).2.2.2
    have u : d (f (g i)) x=e (g i) x := b _ _ (a i hi).2.1 hx
    rw [eq] at u
    exact u
  · rintro ⟨e,b,q⟩
    exact ⟨Pull f e,fun i x hi hx => b _ _ (a _ hi).1 hx,(reorder_law _ _ _ _ _ _ a).mpr q⟩

private theorem match_reordered {t h m d f g} (a : Indexing m f g) :
    CouldMatch t h m (Pull f d) ↔ CouldMatch t h m d := by
  rw [show CouldMatch t h m (Pull f d) ↔ Whole t m (Pull f d) from match_law _ _ _ _,
      show CouldMatch t h m d ↔ Whole t m d from match_law _ _ _ _]
  constructor
  · rintro ⟨i,h,v⟩
    exact ⟨f i,(a _ h).1,v⟩
  · rintro ⟨i,h,v⟩
    refine ⟨g i,(a _ h).2.1,?_⟩
    intro x hx
    change d (f (g i)) x=false
    rw [show f (g i)=i from (a _ h).2.2.2]
    exact v _ hx

theorem menu_law : MenuLaw := by
  intro t m f g d u z a
  constructor
  · intro r h hh
    obtain ⟨x,y⟩ := r h hh
    exact ⟨(match_reordered a).symm.trans x,fun k => (revive a).symm.trans (y k)⟩
  · intro r h hh
    obtain ⟨x,y⟩ := r h hh
    exact ⟨(match_reordered a).trans x,fun k => (revive a).trans (y k)⟩

theorem issue_law : IssueLaw := by
  intro t a z f g d u p index c s
  exact (menu_law _ _ _ _ _ _ _ index).mp (range_law t a z (Pull f d) u p c s)

theorem stop_law : StopLaw := by
  intro t m d u z h j k r a b l n
  have eq : Ceiling u h z=Ceiling u j z := by
    unfold Ceiling addN least
    rw [Nat.min_eq_right l,Nat.min_eq_right n]
  apply ((r h a).2 k).trans
  rw [eq]
  exact ((r j b).2 k).symm

theorem grow_law : GrowLaw := by
  intro t m d u z h r a b
  change h<z at b
  constructor
  · apply ((r (h+1) (show 0<h+1 by omega)).2 _).mpr
    change 0<u+min h z+1 ∧ u+min h z+1≤u+min (h+1) z
    omega
  · intro e
    have q : u+min h z+1≤u+min h z := (((r h a).2 _).mp e).2
    omega

theorem no_hidden_law : NoHiddenLaw := by
  intro t m d u
  constructor
  · rintro ⟨e,s,⟨w,v,lim⟩⟩
    have q : ∀ k x, Exposes t m k d x ↔ Exposes t m k e x := by
      intro k x
      constructor
      · intro a i hi
        obtain ⟨j,hj,hx,f⟩ := a i hi
        exact ⟨j,hj,hx,Eq.trans (Eq.symm (s _ _ hi hx)) f⟩
      · intro a i hi
        obtain ⟨j,hj,hx,f⟩ := a i hi
        exact ⟨j,hj,hx,Eq.trans (s _ _ hi hx) f⟩
    exact ⟨w,(q _ _).mpr v,fun a b f => lim a b ((q _ _).mp f)⟩
  · intro p
    exact ⟨d,fun _ _ _ _ => rfl,p⟩

theorem empty_law : EmptyLaw := by
  intro t h d
  constructor
  · rintro ⟨e,_,i,hi,_⟩
    exact Nat.not_lt_zero _ hi
  · intro k
    constructor
    · rintro ⟨e,_,c⟩
      exact (bound_law _ _ _ _ c).2.2.mpr rfl
    · intro q
      change k=0 at q
      subst k
      exact ⟨d,fun _ _ _ _ => rfl,Withheld.empty_law _ _⟩

end Redactions
