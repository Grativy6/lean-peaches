import KeepQuotes

/-! Shortest permitted view that distinguishes a quote list from its sublist.
    The last column of Delta represents one possible shared-group comparison. -/
namespace FirstReview
open RunNames LineItems Shortest Withheld Redactions KeepQuotes

def Delta : Nat → Menu → View → View → Nat → Menu :=
fun t d g f i j x => selectBit (before x t)
  (andB (notB (d i x)) (d (f j) x)) (notB (sameN (g i) (g (f j))))

def Collapse : Nat → View → View :=
fun t w a => least (w a) t

def Lift : Nat → Menu → Nat → View → View :=
fun t d i w a => Probe t d i (w a)

def Lost : Nat → Nat → Nat → Menu → View → Nat → View → Nat → Nat → Prop :=
fun t h m d g r f k i => someMenu (fun e => someMap (fun w =>
  both (InScope t h m d g e)
    (both (FitsView (addN t h) k e w i)
      (deny (Has (addN t h) r k (Pull f e) w)))))

def Fails : Nat → Nat → Nat → Menu → View → Nat → View → Nat → Prop :=
fun t h m d g r f k => someN (fun i => both (ltN i m) (Lost t h m d g r f k i))

def Within : Nat → Nat → Nat → Menu → View → Nat → View → Nat → Prop :=
fun t h m d g r f k => allMenu (fun e => implies (InScope t h m d g e)
  (allN (fun q => implies (leN q k) (allMap (fun w =>
    iffP (Has (addN t h) m q e w) (Has (addN t h) r q (Pull f e) w))))))

def Earliest : Nat → Nat → Nat → Menu → View → Nat → View → Nat → Prop :=
fun t h m d g r f k => both (Fails t h m d g r f k)
  (allN (fun q => implies (Fails t h m d g r f q) (leN k q)))

def AtLeast : Nat → Menu → View → Nat → View → Nat → Nat → Prop :=
fun t d g r f k i => either (Whole (successor t) r (Delta t d g f i))
  (someN (fun q => both (Cost (successor t) r (Delta t d g f i) q) (leN k q)))

def Chart : Nat → Nat → Menu → View → Nat → View → Nat → Prop :=
fun t m d g r f k =>
  both (someN (fun i => both (ltN i m) (Cost (successor t) r (Delta t d g f i) k)))
    (allN (fun i => implies (ltN i m) (AtLeast t d g r f k i)))

def Prefix : View :=
fun j => j

def Demo : Nat → Menu :=
fun q i x => andB (before i q) (sameN x i)

def Tags : Nat → Nat → View :=
fun q r i => choose (orB (before i q) (sameN i r)) zero one

def CompressLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => allN (fun i => allMenu (fun e => allMap (fun w =>
    implies (Fits r m f) (implies (ltN i m) (implies (InScope t h m d g e)
      (implies (FitsView (addN t h) k e w i)
        (implies (Exposes (addN t h) r k (Pull f e) w)
          (Exposes (successor t) r k (Delta t d g f i) (Collapse t w)))))))))))))))))

def RealizeLaw : Prop :=
allN (fun t => allN (fun h => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => allN (fun i => allMap (fun w =>
    implies (ltN zero h)
      (both (FitsView (addN t h) k (Screen t d g i) (Lift t d i w) i)
        (implies (Exposes (successor t) r k (Delta t d g f i) w)
          (Exposes (addN t h) r k (Pull f (Screen t d g i)) (Lift t d i w)))))))))))))

def TranslateLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => allN (fun i => implies (ltN zero h) (implies (Fits r m f) (implies (ltN i m)
    (iffP (Lost t h m d g r f k i)
      (someMap (fun w => Exposes (successor t) r k (Delta t d g f i) w))))))))))))))

def WindowLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => implies (ltN zero h) (implies (Fits r m f)
    (iffP (Within t h m d g r f k)
      (allN (fun i => implies (ltN i m) (Passes (successor t) r k (Delta t d g f i))))))))))))))

def TargetLaw : Prop :=
allN (fun t => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun i => iffP (Whole (successor t) r (Delta t d g f i))
    (someN (fun j => both (ltN j r) (Serves t d g i (f j))))))))))

def PriceLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => implies (ltN zero h) (implies (Fits r m f)
    (iffP (Earliest t h m d g r f k) (Chart t m d g r f k)))))))))))

def CeilingLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => implies (ltN zero h) (implies (Fits r m f)
    (implies (Earliest t h m d g r f k) (leN k (least r (successor t)))))))))))))

def SufficesLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => implies (ltN zero h) (implies (Fits r m f)
    (implies (leN (least r (successor t)) k)
      (iffP (Within t h m d g r f k) (Sound t h m d g r f))))))))))))

def StableLaw : Prop :=
allN (fun t => allN (fun h => allN (fun j => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  allN (fun k => implies (ltN zero h) (implies (ltN zero j) (implies (Fits r m f)
    (iffP (Earliest t h m d g r f k) (Earliest t j m d g r f k)))))))))))))

def BuildLaw : Prop :=
allN (fun t => allN (fun h => allN (fun r => allN (fun q =>
  implies (ltN zero h) (implies (leN q t) (implies (ltN q r)
    (both (Within t h (successor r) (Demo q) (Tags q r) r Prefix q)
      (Earliest t h (successor r) (Demo q) (Tags q r) r Prefix (successor q)))))))))

def BlankLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMap (fun g => allN (fun r => allMap (fun f =>
  implies (Fits r m f) (iffP (Fails t h m d g r f zero)
    (both (ltN zero m) (eqN r zero))))))))))

private theorem front {t x : Nat} (d : Menu) (g f : View) (i j : Nat) (h : x<t) :
    Delta t d g f i j x=(!d i x && d (f j) x) := by
  simp [Delta,selectBit,before,h,andB,notB]

private theorem extra (t : Nat) (d : Menu) (g f : View) (i j : Nat) :
    Delta t d g f i j t=notB (sameN (g i) (g (f j))) := by
  simp [Delta,selectBit,before]

theorem compress_law : CompressLaw := by
  rintro t h m d g r f k i e w range hi ⟨agree,groups⟩ yes no j hj
  obtain ⟨a,ha,lt,b⟩ := no j hj
  have u : e i (w a)=false := yes _ ha lt
  have v : e (f j) (w a)=true := b
  have row := range j hj
  refine ⟨a,ha,show min (w a) t<t+1 by omega,?_⟩
  by_cases l : w a<t
  · have x : d i (w a)=false := Eq.trans (agree _ _ hi l) u
    have y : d (f j) (w a)=true := Eq.trans (agree _ _ row l) v
    change Delta _ _ _ _ _ _ (min (w a) t)=true
    rw [Nat.min_eq_left (Nat.le_of_lt l),front _ _ _ _ _ l,x,y];rfl
  · have diff : g i≠g (f j) := by
      intro eq
      have z : e i (w a)=e (f j) (w a) :=
        groups i (f j) _ hi row eq (Nat.le_of_not_gt l) lt
      rw [u,v] at z;contradiction
    change Delta _ _ _ _ _ _ (min (w a) t)=true
    rw [Nat.min_eq_right (Nat.le_of_not_gt l),extra]
    simp [notB,sameN,diff]

private theorem pluck (t : Nat) (d : Menu) (i x : Nat) :
    Probe t d i x=t ∨ (x<t ∧ d i x=false ∧ Probe t d i x=x) := by
  by_cases u : x<t
  · cases v : d i x
    · exact Or.inr ⟨u,rfl,by simp [Probe,choose,andB,before,notB,u,v]⟩
    · exact Or.inl (by simp [Probe,choose,andB,before,notB,u,v])
  · exact Or.inl (by simp [Probe,choose,andB,before,notB,u])

private theorem hit_screen {t x : Nat} {d : Menu} {g f : View} {i j : Nat}
    (lt : x<t+1) (h : Miss (Delta t d g f i) j x) :
    Probe t d i x=x ∧ Screen t d g i (f j) x=true := by
  change Delta t d g f i j x=true at h
  by_cases e : x=t
  · subst x
    rw [extra] at h
    exact ⟨by simp [Probe,choose,before,andB],by simpa [Screen,before,selectBit] using h⟩
  · have l : x<t := by omega
    rw [front _ _ _ _ _ l,Bool.and_eq_true] at h
    have u : d i x=false := by simpa using h.1
    exact ⟨by simp [Probe,choose,before,notB,andB,u,l],
      by simpa [Screen,selectBit,before,l] using h.2⟩

theorem realize_law : RealizeLaw := by
  intro t h d g r f k i w hh
  constructor
  · intro a _ _
    change Screen _ _ _ _ i (Probe t d i (w a))=false
    rcases pluck t d i (w a) with p|⟨v,u,e⟩
    · rw [p];simp [Screen,selectBit,before,notB,sameN]
    · rw [e];simp [Screen,selectBit,before,v,u]
  · intro z j hj
    obtain ⟨a,ha,l,u⟩ := z j hj
    obtain ⟨e,y⟩ := hit_screen l u
    change w a<t+1 at l
    change 0<h at hh
    refine ⟨a,ha,?_⟩
    unfold Lift
    rw [e]
    exact ⟨show w a<t+h by omega,y⟩

theorem translate_law : TranslateLaw := by
  intro t h m d g r f k i hh range hi
  constructor
  · rintro ⟨e,w,ad,v,absent⟩
    exact ⟨_,compress_law t h m d g r f k i e w range hi ad v
      ((view_law _ _ _ _ _).mp absent)⟩
  · rintro ⟨w,z⟩
    obtain ⟨yes,no⟩ := realize_law t h d g r f k i w hh
    exact ⟨_,_,screen_law _ _ _ _ _ _,yes,(view_law _ _ _ _ _).mpr (no z)⟩

private theorem no_gap {t h m r k : Nat} {d : Menu} {g f : View}
    (ok : Within t h m d g r f k) {q : Nat} (lt : q≤k) (o : Fails t h m d g r f q) : False := by
  obtain ⟨i,hi,e,w,v,a,b⟩ := o
  exact b ((ok _ v _ lt _).mp ⟨i,hi,a⟩)

theorem window_law : WindowLaw := by
  intro t h m d g r f k hh range
  constructor
  · intro ok i hi w
    apply Classical.byContradiction
    intro bad
    exact no_gap ok (Nat.le_refl k)
      ⟨i,hi,(translate_law t h m d g r f k i hh range hi).mpr
        ⟨w,(view_law _ _ _ _ _).mp bad⟩⟩
  · intro a e v q small w
    constructor
    · rintro ⟨i,hi,yes⟩
      apply Classical.byContradiction
      intro no
      obtain ⟨x,z⟩ := (translate_law t h m d g r f q i hh range hi).mp ⟨e,w,v,yes,no⟩
      exact (view_law _ _ _ _ _).mpr z (shorter_law _ _ _ _ _ small (a i hi) x)
    · rintro ⟨j,hj,p⟩
      exact ⟨f j,range _ hj,p⟩

theorem target_law : TargetLaw := by
  intro t d g r f i
  constructor
  · rintro ⟨j,hj,all⟩
    refine ⟨j,hj,?_,?_⟩
    · have u : Delta t d g f i j t=false := all _ (Nat.lt_succ_self _)
      rw [extra] at u
      by_cases e : g i=g (f j)
      · exact e
      · simp [notB,sameN,e] at u
    · intro x hx v
      change d i x=false at v
      have u : Delta t d g f i j x=false := all x (Nat.lt_succ_of_lt hx)
      simpa [front _ _ _ _ _ hx,v,eqB,off] using u
  · rintro ⟨j,hj,e,v⟩
    refine ⟨j,hj,?_⟩
    intro x hx
    change Delta t d g f i j x=false
    by_cases u : x=t
    · subst x
      rw [extra];simp [notB,sameN,show g i=g (f j) from e]
    · change x<t+1 at hx
      have l : x<t := by omega
      rw [front _ _ _ _ _ l]
      cases p : d i x
      · rw [show d (f j) x=false from v _ l p];rfl
      · rfl

theorem price_law : PriceLaw := by
  intro t h m d g r f k hh range
  constructor
  · rintro ⟨⟨i,hi,c⟩,lim⟩
    obtain ⟨w,e⟩ := (translate_law _ _ _ _ _ _ _ _ _ hh range hi).mp c
    constructor
    · refine ⟨i,hi,w,e,?_⟩
      intro q v x
      exact lim _ ⟨i,hi,(translate_law _ _ _ _ _ _ _ _ _ hh range hi).mpr ⟨v,x⟩⟩
    · intro j hj
      by_cases z : Whole (t+1) r (Delta t d g f j)
      · exact Or.inl z
      obtain ⟨q,b⟩ := (find_law _ _ _).mp z
      refine Or.inr ⟨q,b,?_⟩
      obtain ⟨v,x,_⟩ := b
      exact lim _ ⟨j,hj,(translate_law _ _ _ _ _ _ _ _ _ hh range hj).mpr ⟨v,x⟩⟩
  · rintro ⟨⟨i,hi,w,e,_⟩,bound⟩
    refine ⟨⟨i,hi,(translate_law _ _ _ _ _ _ _ _ _ hh range hi).mpr ⟨w,e⟩⟩,?_⟩
    rintro b ⟨j,hj,y⟩
    obtain ⟨v,x⟩ := (translate_law _ _ _ _ _ _ _ _ _ hh range hj).mp y
    rcases bound j hj with ⟨l,hl,all⟩|⟨q,⟨_,_,lim⟩,le⟩
    · obtain ⟨a,ha,lt,bad⟩ := x _ hl
      exact Bool.noConfusion (show true=false from Eq.trans (Eq.symm bad) (all _ lt))
    · exact Nat.le_trans le (lim _ _ x)

theorem ceiling_law : CeilingLaw := by
  intro t h m d g r f k hh range p
  obtain ⟨⟨_,_,c⟩,_⟩ := (price_law _ _ _ _ _ _ _ _ hh range).mp p
  have q := bound_law _ _ _ _ c
  exact Nat.le_min.mpr ⟨q.2.1,q.1⟩

theorem suffices_law : SufficesLaw := by
  intro t h m d g r f k hh range b
  constructor
  · intro ok
    refine (KeepQuotes.exact_law _ _ _ _ _ _ _ hh).mpr ⟨range,?_⟩
    intro i hi
    apply (target_law _ _ _ _ _ i).mp
    have a := (window_law _ _ _ _ _ _ _ _ hh range).mp ok i hi
    have h0 : min (t+1) r ≤ k := by
      change min r (t+1) ≤ k at b
      omega
    exact ((threshold_law (t+1) r k).mpr h0 _).mp a
  · exact fun sound e x q _ => sound.2 e x q

theorem stable_law : StableLaw := by
  intro t h j m d g r f k hh hj range
  exact (price_law t h m d g r f k hh range).trans (price_law t j m d g r f k hj range).symm

private theorem demo_hit {t q r j x : Nat} (qt : q≤t) (qr : q<r)
    (jr : j<r) (xs : x<t+1) :
    Miss (Delta t (Demo q) (Tags q r) Prefix r) j x ↔ x=if j<q then j else t := by
  have nr : ¬r<q := by omega
  have u : Tags q r r=0 := by simp [Tags,choose,sameN,orB,zero]
  have ne : j≠r := Nat.ne_of_lt jr
  by_cases y : x<t
  · change Delta t (Demo q) (Tags q r) Prefix r j x=true ↔ _
    rw [front _ _ _ _ _ y]
    by_cases a : j<q
    · by_cases b : x=j
      · subst x; simp [Demo,before,andB,nr,a,Prefix,sameN]
      · simp [Demo,before,andB,nr,a,Prefix,sameN,b]
    · simp [Demo,before,andB,nr,a,Prefix,Nat.ne_of_lt y]
  · have z : x=t := by omega
    subst x
    change Delta t (Demo q) (Tags q r) Prefix r j t=true ↔ _
    rw [extra,u]
    by_cases a : j<q
    · simp [Prefix,Tags,orB,before,sameN,ne,choose,notB,zero,a,show t≠j by omega]
    · simp [Prefix,Tags,orB,before,sameN,ne,choose,notB,one,a]

theorem build_law : BuildLaw := by
  intro t h r q hh qt qr
  change q≤t at qt
  change q<r at qr
  have valid : Fits r (r+1) Prefix := fun _ a => Nat.lt_succ_of_lt a
  let data := Delta t (Demo q) (Tags q r) Prefix r
  have dis : Apart (t+1) (q+1) data := by
    intro i j x hi hj hx a b
    change i<q+1 at hi
    change j<q+1 at hj
    have u := (demo_hit qt qr (show i<r by omega) hx).mp a
    have v := (demo_hit qt qr (show j<r by omega) hx).mp b
    change i=j
    split at u <;> split at v <;> omega
  have ok : Within t h (r+1) (Demo q) (Tags q r) r Prefix q := by
    apply (window_law _ _ _ _ _ _ _ _ hh valid).mpr
    intro i hi w
    change i<r+1 at hi
    by_cases e : i=r
    · subst i
      obtain ⟨j,hj,agree⟩ := disjoint_law _ _ q data (Nat.lt_succ_self _) dis w
      exact ⟨j,Nat.lt_of_lt_of_le hj qr,agree⟩
    · have z : i<r := by omega
      obtain ⟨j,hj,f⟩ := (target_law t (Demo q) (Tags q r) r Prefix i).mpr
        ⟨i,z,rfl,fun _ _ a => a⟩
      exact ⟨j,hj,fun _ _ x => f _ x⟩
  refine ⟨ok,⟨r,Nat.lt_succ_self _,?_⟩,?_⟩
  · apply (translate_law _ _ _ _ _ _ _ _ _ hh valid (Nat.lt_succ_self r)).mpr
    let w := fun a => if a<q then a else t
    refine ⟨w,?_⟩
    intro j hj
    change j<r at hj
    by_cases u : j<q
    · have v : w j<t+1 := by unfold w;split <;> omega
      exact ⟨j,Nat.lt_succ_of_lt u,v,(demo_hit qt qr hj v).mpr rfl⟩
    · have l : w q=t := by simp [w]
      have v : w q<t+1 := by omega
      exact ⟨q,Nat.lt_succ_self q,v,(demo_hit qt qr hj v).mpr (by simp [l,u])⟩
  · intro k bad
    by_cases e : k≤q
    · exact (no_gap ok e bad).elim
    · change q+1≤k
      omega

theorem blank_law : BlankLaw := by
  intro t h m d g r f _
  constructor
  · rintro ⟨i,hi,e,w,_,_,none⟩
    refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le i) hi,?_⟩
    by_cases b : 0<r
    · exact (none ⟨0,b,fun _ a => (Nat.not_lt_zero _ a).elim⟩).elim
    · change r=0;omega
  · rintro ⟨hm,hr⟩
    refine ⟨0,hm,Screen t d g 0,id,screen_law _ _ _ _ _ _,fun _ a => (Nat.not_lt_zero _ a).elim,?_⟩
    rintro ⟨j,hj,_⟩
    change r=0 at hr
    change j<r at hj
    omega

end FirstReview
