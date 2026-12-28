import SunflowerGaps
namespace OneBend
open SunflowerGaps

def orB (x y : Bool) := x || y
def notB (x : Bool) := !x
def prod (a b : Nat) := a*b
def double (u : Zed) := u+u
def negZ (z : Zed) := -z
def someN (p : Nat → Prop) := ∃ n, p n
def someM (p : Mask → Prop) := ∃ m, p m
def allLater (f : Spot → Field → Bool) : Field → Bool
  | [] => true
  | p::r => f p r && allLater f r
def inMask (l : Field) : Mask := fun p => decide (p ∈ l)
def inRange (x y z : Zed) := (x≤z ∧ z≤y) ∨ (y≤z ∧ z≤x)
def leZ (x y : Zed) := x ≤ y
def positive (d : Nat) := 0 < d
def triple (p q z : Spot) : Field := [p,q,z]

def Joint : Mask → Mask → Mask :=
fun m s p => orB (m p) (s p)

def Shared : Mask → Mask → Mask :=
fun m s p => andB (m p) (s p)

def Inside : Field → Mask → Mask → Prop :=
fun l m t => allP (fun p => imp (member l p) (imp (yes (m p)) (yes (t p))))

def OneLine : Nat → Mask → Prop :=
fun w m => someZ (fun u => someZ (fun v => someZ (fun h =>
  both (Proper u v) (Nested m (Band w u v h)))))

def TwoLines : Nat → Mask → Prop :=
fun w m => someM (fun s => someM (fun t =>
  both (OneLine w s) (both (OneLine w t) (Nested m (Joint s t)))))

def Within : Nat → Nat → Zed → Zed → Prop :=
fun w d x y => leZ (mag (double (subZ (mulZ (castZ d) x) y))) (castZ (prod w d))

def Cell : Nat → Nat → Spot → Spot → Prop :=
fun w d p z => both (Within w d (xx p) (xx z)) (Within w d (yy p) (yy z))

def OnLine : Zed → Zed → Spot → Spot → Prop :=
fun u v c z => eqZ (Dot u v z) (Dot u v c)

def Segment : Spot → Spot → Spot → Prop :=
fun c a z => both (OnLine (Ydiff c a) (negZ (Xdiff c a)) c z)
  (both (inRange (xx c) (xx a) (xx z)) (inRange (yy c) (yy a) (yy z)))

def Arm : Spot → Spot → Prop :=
fun c a => Proper (Ydiff c a) (negZ (Xdiff c a))

def Touch : Nat → Nat → Spot → Spot → Spot → Spot → Prop :=
fun w d c a b p => someP (fun z =>
  both (Cell w d p z) (either (Segment c a z) (Segment c b z)))

def Trace : Nat → Nat → Spot → Spot → Spot → Mask → Prop :=
fun w d c a b m => both (positive d) (both (Arm c a) (both (Arm c b)
  (allP (fun p => imp (yes (m p)) (Touch w d c a b p)))))

def Bend : Nat → Mask → Prop :=
fun w m => someN (fun d => someP (fun c => someP (fun a => someP (fun b =>
  Trace w d c a b m))))

def Corner : Nat → Mask → Prop :=
fun w m => someN (fun d => someP (fun c => someP (fun a => someP (fun b =>
  both (deny (eqZ (Area c a b) zz)) (Trace w d c a b m)))))

def Cap : Nat → Field → Nat → Prop :=
fun w l n => allM (fun m => imp (TwoLines w m) (below (hits l m) n))

def Reaches : Nat → Field → Nat → Prop :=
fun w l n => someM (fun m => both (Corner w m) (same (hits l m) n))

def Allowance : Nat → Field → Nat → Prop :=
fun w l f => someM (fun m => both (Bend w m) (below (lengthOf l) (plus (hits l m) f)))

def PossibleSize : Nat → Field → Nat → Prop :=
fun w l n => someM (fun m => both (Bend w m) (below n (hits l m)))

def Rare : Nat → Field → Nat → Mask → Prop :=
fun w l k t => allM (fun m => imp (OneLine w m)
    (either (below (hits l m) k) (Inside l m t)))

def PairTest : Nat → Nat → Mask → Spot → Spot → Field → Bool :=
fun w k t a b l => orB (leb (hits l (Near w a b)) k)
    (andB (andB (t a) (t b)) (every l (fun p => orB (notB (Near w a b p)) (t p))))

def FlagTest : Nat → Nat → Mask → Field → Bool :=
fun w k t l => allLater (fun a => allLater (PairTest w k t a)) l

def StripOf : Nat → Nat → Zed → Zed → Spot → Mask :=
fun w d u v c => Band w (mulZ (castZ d) u) (mulZ (castZ d) v) (double (Dot u v c))

def LowerEdge : Nat → Zed → Zed → Spot → Spot → Prop :=
fun w u v p q => leZ (Dot u v p) (addZ (Dot u v q) (mulZ (castZ w) (Norm u v)))

def Supported : Nat → Mask → Spot → Prop :=
fun w m p => someZ (fun u => someZ (fun v =>
  both (Proper u v) (allP (fun q => imp (yes (m q)) (LowerEdge w u v p q)))))

def FitsAll : Nat → Field → Prop :=
fun w l => someM (fun m => both (Bend w m) (Admits m l))

def InclusionLaw : Prop :=
allS (fun l => allM (fun m => allM (fun t => 
  imp (Inside l m t) (below (hits l m) (hits l t)))))

def AccountingLaw : Prop :=
allS (fun l => allM (fun m => allM (fun s => 
  same (plus (hits l (Joint m s)) (hits l (Shared m s))) (plus (hits l m) (hits l s)))))

def SegmentLaw : Prop :=
allP (fun c => allP (fun a => allP (fun z => 
  imp (yes (smaller (xx a) (xx c))) (imp (Segment c a z) (leZ (xx z) (xx c))))))

def ScaleLaw : Prop :=
allN (fun d => allZ (fun u => allZ (fun v => 
  imp (positive d) (imp (Proper u v) (Proper (mulZ (castZ d) u) (mulZ (castZ d) v))))))

def BoxLaw : Prop :=
allN (fun w => allN (fun d => allZ (fun u => allZ (fun v => allP (fun c => allP (fun p => allP (fun z => 
  imp (Cell w d p z) (imp (OnLine u v c z) (yes (StripOf w d u v c p))))))))))

def ArmLaw : Prop :=
allN (fun w => allN (fun d => allP (fun c => allP (fun a => 
  imp (positive d) (imp (Arm c a) (OneLine w (StripOf w d (Ydiff c a) (negZ (Xdiff c a)) c)))))))

def ExtensionLaw : Prop :=
allN (fun w => allM (fun m => 
  imp (Bend w m) (TwoLines w m)))

def CornerLaw : Prop :=
allN (fun w => allM (fun m => 
  imp (Corner w m) (Bend w m)))

def SingleLaw : Prop :=
allN (fun w => allS (fun l => allN (fun n => allM (fun m => 
  imp (Ceiling w l n) (imp (OneLine w m) (below (hits l m) n))))))

def DoubleLaw : Prop :=
allN (fun w => allS (fun l => allN (fun n => 
  imp (Ceiling w l n) (Cap w l (plus n n)))))

def FlagLaw : Prop :=
allN (fun w => allN (fun k => allM (fun t => allS (fun l => 
  imp (yes (FlagTest w k t l)) (Rare w l (plus k two) t)))))

def BottleneckLaw : Prop :=
allN (fun w => allS (fun l => allN (fun k => allN (fun n => allM (fun t => 
  imp (Rare w l k t) (imp (below (hits l t) n)
    (imp (below k n) (Cap w l (plus n k)))))))))

def GuaranteeLaw : Prop :=
allN (fun w => allS (fun l => allN (fun n => allN (fun f => 
  imp (Cap w l n) (imp (Reaches w l n)
    (iffP (PossibleSize w l f) (below f n)))))))

def LossLaw : Prop :=
allN (fun w => allS (fun l => allN (fun n => allN (fun f => 
  imp (Cap w l n) (imp (Reaches w l n)
    (iffP (Allowance w l f) (below (lengthOf l) (plus n f))))))))

def HalfPlaneLaw : Prop :=
allP (fun c => allP (fun a => allP (fun z => allZ (fun u => allZ (fun v => 
  imp (Arm c a) (imp (Segment c a z)
    (imp (leZ (Dot u v c) (Dot u v a)) (leZ (Dot u v c) (Dot u v z)))))))))

def EdgeLaw : Prop :=
allN (fun w => allM (fun m => allP (fun p => 
  imp (Bend w m) (imp (yes (m p)) (Supported w m p)))))

def TripleLaw : Prop :=
allN (fun w => allP (fun p => allP (fun q => allP (fun z => 
  FitsAll w (triple p q z)))))

theorem inclusion_law : InclusionLaw := by
  intro l m t h
  unfold below hits
  induction l with
  | nil => exact Nat.le_refl _
  | cons a r ih =>
    have b := ih (fun p hp => h p (List.mem_cons_of_mem a hp))
    simp only [List.filter_cons]
    by_cases e : m a=true
    · have f := h a (List.mem_cons_self ..) e
      unfold yes at f
      simp only [e,f,ite_true,List.length_cons]
      omega
    · simp only [e,Bool.false_eq_true,ite_false]
      split
      · rw [List.length_cons]; omega
      · exact b

theorem accounting_law : AccountingLaw := by
  intro l m s
  unfold same plus hits Joint Shared orB andB
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.filter_cons]
    cases m a <;> cases s a <;> simp only [Bool.true_or,Bool.false_or,
      Bool.true_and,Bool.false_and,ite_true,Bool.false_eq_true,ite_false,List.length_cons] <;> omega

theorem segment_law : SegmentLaw := by
  intro c a z h f
  have hz := f.2.1
  unfold yes smaller at h
  unfold inRange at hz
  unfold leZ
  have le := of_decide_eq_true h
  exact hz.elim (fun e => Int.le_trans e.2 le) (fun e => e.2)

private theorem good_norm (u v : Zed) :
    Proper u v ↔ (u.natAbs+v.natAbs)≠0 := by
  unfold Proper deny eqZ Norm zz addZ mag
  rw [← Int.natCast_add]
  exact ⟨fun h e => h (by rw [e];rfl),fun h e => h (Int.ofNat_inj.mp e)⟩

theorem scale_law : ScaleLaw := by
  intro d u v h g
  apply (good_norm _ _).mpr
  unfold mulZ castZ
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,← Nat.mul_add]
  exact Nat.mul_ne_zero (Nat.ne_of_gt h) ((good_norm u v).mp g)

private theorem side {w d : Nat} {x y : Zed} (h : Within w d x y) :
    (double ((d:Int)*x-y)).natAbs ≤ w*d := by
  unfold Within leZ mag prod castZ mulZ subZ at h
  exact Int.ofNat_le.mp h

theorem box_law : BoxLaw := by
  intro w d u v c p z h e
  let U := double ((d:Int)*xx p-xx z)
  let V := double ((d:Int)*yy p-yy z)
  have hx : U.natAbs ≤ w*d := side h.1
  have hy : V.natAbs ≤ w*d := side h.2
  have equality :
      subZ (addZ (Dot (mulZ (castZ d) u) (mulZ (castZ d) v) p)
        (Dot (mulZ (castZ d) u) (mulZ (castZ d) v) p)) (double (Dot u v c)) =
      u*U + v*V := by
    unfold OnLine eqZ at e
    rw [← e]
    unfold U V subZ addZ double Dot mulZ castZ
    unfold addZ
    grind
  unfold yes StripOf Band smaller
  rw [decide_eq_true_eq,equality]
  unfold Norm addZ mag mulZ castZ
  rw [← Int.natCast_add,← Int.natCast_mul,Int.ofNat_le]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left u.natAbs hx)
    (Nat.mul_le_mul_left v.natAbs hy))
  exact Nat.le_of_eq (by grind)

theorem arm_law : ArmLaw := by
  intro w d c a pos arm
  exact ⟨_,_,_,scale_law d _ _ pos arm,fun _ e => e⟩

theorem extension_law : ExtensionLaw := by
  rintro w m ⟨d,c,a,b,pos,ha,hb,ok⟩
  refine ⟨_,_,arm_law w d c a pos ha,arm_law w d c b pos hb,?_⟩
  intro p hp
  obtain ⟨z,cell,which⟩ := ok p hp
  unfold yes Joint orB
  rw [Bool.or_eq_true]
  exact Or.elim which (fun h => Or.inl (box_law _ _ _ _ _ _ _ cell h.1))
    (fun h => Or.inr (box_law _ _ _ _ _ _ _ cell h.1))

theorem corner_law : CornerLaw := by
  rintro w m ⟨d,c,a,b,_,h⟩
  exact ⟨d,c,a,b,h⟩

theorem single_law : SingleLaw := by
  rintro w l n m cap ⟨u,v,h,ok,sub⟩
  exact Nat.le_trans (inclusion_law l m _ (fun p _ => sub p)) (cap u v h ok)

private theorem combined {l : Field} {m s t : Mask} (sub : Nested m (Joint s t)) :
    hits l m ≤ hits l s + hits l t := by
  have h := inclusion_law l m _ (fun p _ => sub p)
  have eq := accounting_law l s t
  unfold same plus at eq
  unfold below at h
  omega

theorem double_law : DoubleLaw := by
  rintro w l n cap m ⟨s,t,hs,ht,sub⟩
  exact Nat.le_trans (combined sub)
    (Nat.add_le_add (single_law w l n s cap hs) (single_law w l n t cap ht))

private theorem grow {l : Field} {m t : Mask} {a : Spot}
    (here : yes (m a) → yes (t a)) (later : Inside l m t) : Inside (a::l) m t := by
  intro p hp
  rcases List.mem_cons.mp hp with e|e
  · subst p; exact here
  · exact later p e

private theorem skip_count {a : Spot} {m : Mask} {l : Field} (e : ¬ yes (m a)) :
    hits (a::l) m = hits l m := by
  unfold yes at e
  simp [hits,e]

private theorem add_count {a : Spot} {m : Mask} {l : Field} (e : yes (m a)) :
    hits (a::l) m = hits l m + 1 := by
  unfold yes at e
  simp [hits,e]

private theorem first_hit {w k : Nat} {a : Spot} {l : Field} {m t : Mask}
    (triangle : ∀ b p, yes (m b) → yes (m p) → yes (Near w a b p))
    (test : allLater (PairTest w k t a) l = true) :
    hits l m ≤ k+1 ∨ (yes (t a) ∧ Inside l m t) := by
  induction l with
  | nil => exact Or.inl (Nat.zero_le _)
  | cons b r ih =>
    rw [allLater,Bool.and_eq_true] at test
    by_cases e : yes (m b)
    · have ok := test.1
      unfold PairTest orB at ok
      rw [Bool.or_eq_true] at ok
      rcases ok with lo|marked
      · have far : Inside r m (Near w a b) := fun p _ => triangle b p e
        left
        rw [add_count e]
        exact Nat.succ_le_succ (Nat.le_trans (inclusion_law _ _ _ far) (of_decide_eq_true lo))
      · unfold andB at marked
        rw [Bool.and_eq_true,Bool.and_eq_true] at marked
        refine Or.inr ⟨marked.1.1,grow (fun _ => marked.1.2) ?_⟩
        intro p hp hit
        have f := List.all_eq_true.mp marked.2 p hp
        have h : Near w a b p = true := triangle b p e hit
        simpa [orB,notB,h,yes] using f
    · rcases ih test.2 with low|⟨keep,tail⟩
      · left; rw [skip_count e]; exact low
      · exact Or.inr ⟨keep,grow (fun h => False.elim (e h)) tail⟩

theorem flag_law : FlagLaw := by
  rintro w k t l test m ⟨u,v,h,good,sub⟩
  unfold yes FlagTest at test
  induction l with
  | nil => exact Or.inl (Nat.zero_le _)
  | cons a r ih =>
    rw [allLater,Bool.and_eq_true] at test
    by_cases e : yes (m a)
    · have three : ∀ b p, yes (m b) → yes (m p) → yes (Near w a b p) :=
        fun b p hb hp => strip_law _ _ _ _ _ _ _ good (sub _ e) (sub _ hb) (sub _ hp)
      rcases first_hit three test.1 with low|⟨keep,tail⟩
      · left; rw [add_count e]; exact Nat.succ_le_succ low
      · exact Or.inr (grow (fun _ => keep) tail)
    · rcases ih test.2 with low|tail
      · left; rw [skip_count e]; exact low
      · exact Or.inr (grow (fun h => False.elim (e h)) tail)

theorem bottleneck_law : BottleneckLaw := by
  rintro w l k n t small bound order m ⟨a,b,ha,hb,sub⟩
  have upper := combined (l:=l) sub
  change hits l t ≤ n at bound
  change k ≤ n at order
  change hits l m ≤ n+k
  have count : ∀ s, Inside l s t → hits l s ≤ n :=
    fun s h => Nat.le_trans (inclusion_law l _ _ h) bound
  rcases small a ha with al|ai <;> rcases small b hb with bl|bi
  · unfold below at al bl; omega
  · have := count b bi; unfold below at al; omega
  · have := count a ai; unfold below at bl; omega
  · apply Nat.le_trans (count m ?_) (Nat.le_add_right n k)
    intro z hz e
    have f := sub z e
    unfold yes Joint orB at f
    rw [Bool.or_eq_true] at f
    exact Or.elim f (ai z hz) (bi z hz)

theorem guarantee_law : GuaranteeLaw := by
  intro w l n f cap tight
  constructor
  · rintro ⟨m,bend,lower⟩
    exact Nat.le_trans lower (cap m (extension_law _ _ bend))
  · intro le
    obtain ⟨m,strict,eq⟩ := tight
    exact ⟨m,corner_law _ _ strict,by unfold same at eq;rw [eq];exact le⟩

theorem loss_law : LossLaw := by
  intro w l n f cap tight
  constructor
  · rintro ⟨m,bend,lower⟩
    exact Nat.le_trans lower (Nat.add_le_add_right (cap m (extension_law _ _ bend)) f)
  · intro le
    obtain ⟨m,strict,eq⟩ := tight
    exact ⟨m,corner_law _ _ strict,by unfold same at eq;rw [eq];exact le⟩

private theorem sign_step (c a z f g : Int)
    (hne : a≠c) (between : inRange c a z) (ord : 0 ≤ g)
    (eq : (a-c)*f = (z-c)*g) : 0 ≤ f := by
  change (c ≤ z ∧ z ≤ a) ∨ (a ≤ z ∧ z ≤ c) at between
  by_cases hf : 0 ≤ f
  · exact hf
  rcases between with ⟨cz,za⟩|⟨az,zc⟩
  · have := Int.mul_nonneg (show 0 ≤ z-c by omega) ord
    have := Int.mul_neg_of_pos_of_neg (by omega : 0 < a-c) (by omega : f<0)
    omega
  · have := Int.mul_nonpos_of_nonpos_of_nonneg (show z-c ≤ 0 by omega) ord
    have := Int.mul_pos_of_neg_of_neg (by omega : a-c<0) (by omega : f<0)
    omega

theorem half_plane_law : HalfPlaneLaw := by
  rintro c a z u v g ⟨onL,x,y⟩ h
  unfold leZ at h ⊢
  have nonnegative := Int.sub_nonneg_of_le h
  have aligned : (yy a-yy c)*(xx z-xx c) = (xx a-xx c)*(yy z-yy c) := by
    unfold OnLine eqZ Dot Xdiff Ydiff negZ subZ addZ mulZ at onL
    grind
  apply Int.le_of_sub_nonneg
  by_cases ne : xx a ≠ xx c
  · apply sign_step _ _ _ _ _ ne x nonnegative
    unfold Dot addZ mulZ
    grind
  · have ny : yy a ≠ yy c := by
      intro e
      apply g
      simp [eqZ,Norm,mag,zz,Ydiff,Xdiff,negZ,subZ,addZ,e,(show xx a = xx c by grind)]
    apply sign_step _ _ _ _ _ ny y nonnegative
    unfold Dot addZ mulZ
    grind

private theorem deviation {w d : Nat} (u v : Zed) {p r : Spot} (cell : Cell w d p r) :
    (2*((d:Int)*Dot u v p-Dot u v r)).natAbs ≤ w*d*(u.natAbs+v.natAbs) := by
  let X := double ((d:Int)*xx p-xx r)
  let Y := double ((d:Int)*yy p-yy r)
  have hx : X.natAbs ≤ w*d := side cell.1
  have hy : Y.natAbs ≤ w*d := side cell.2
  have eq : 2*((d:Int)*Dot u v p-Dot u v r) = u*X+v*Y := by
    unfold Dot addZ mulZ X Y double
    grind
  rw [eq]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
    (Nat.le_of_eq (by grind))

private theorem projected {w d : Nat} (pos : positive d) {p r q s : Spot} {u v : Zed}
    (pr : Cell w d p r) (qs : Cell w d q s) (e : Dot u v r ≤ Dot u v s) :
    LowerEdge w u v p q := by
  have lo := Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr (deviation u v pr))
  have hv := deviation u v qs
  rw [← Int.natAbs_neg] at hv
  have hi := Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr hv)
  unfold LowerEdge leZ Norm addZ mulZ castZ mag
  have pd : 0 < (d:Int) := Int.ofNat_lt.mpr pos
  apply Int.le_of_mul_le_mul_left _ pd
  have eq : (d:Int) * (Dot u v q + (w:Int)*((u.natAbs:Int)+(v.natAbs:Int))) =
      d*Dot u v q + ((w*d*(u.natAbs+v.natAbs) : Nat):Int) := by
    simp only [Int.natCast_mul, Int.natCast_add]
    grind
  rw [eq]
  grind

private theorem direction {c a b : Spot} (ha : Arm c a) :
    ∃ u v, Proper u v ∧ Dot u v c ≤ Dot u v b ∧
      ∀ z, Segment c a z → Dot u v z = Dot u v c := by
  let u := Ydiff c a
  let v := negZ (Xdiff c a)
  by_cases ok : Dot u v c ≤ Dot u v b
  · exact ⟨u,v,ha,ok,fun _ x => x.1⟩
  · have flip (z : Spot) : Dot (-u) (-v) z = -Dot u v z := by
      unfold Dot addZ mulZ
      grind
    refine ⟨-u,-v,?_,?_,?_⟩
    · apply (good_norm _ _).mpr
      rw [Int.natAbs_neg,Int.natAbs_neg]
      exact (good_norm _ _).mp ha
    · rw [flip,flip]; grind
    · intro z hz
      rw [flip,flip,show Dot u v z = Dot u v c from hz.1]

private theorem edge_of_arm {w d : Nat} {m : Mask} {p r c a b : Spot}
    (pos : positive d) (ha : Arm c a) (hb : Arm c b)
    (ok : ∀ q, yes (m q) → Touch w d c a b q) (pr : Cell w d p r) (edge : Segment c a r) :
    Supported w m p := by
  obtain ⟨u,v,g,side,onA⟩ := direction (b:=b) ha
  refine ⟨u,v,g,?_⟩
  intro q hq
  obtain ⟨s,cell,hit⟩ := ok q hq
  apply projected pos pr cell
  rw [onA r edge]
  rcases hit with sA | sB
  · exact Int.le_of_eq (onA s sA).symm
  · exact half_plane_law c b s u v hb sB side

theorem edge_law : EdgeLaw := by
  rintro w m p ⟨d,c,a,b,pos,ha,hb,ok⟩ hp
  obtain ⟨r,cell,edge⟩ := ok p hp
  rcases edge with e|e
  · exact edge_of_arm pos ha hb ok cell e
  · apply edge_of_arm pos hb ha _ cell e
    intro q hq
    obtain ⟨s,h,i⟩ := ok q hq
    exact ⟨s,h,Or.symm i⟩

private theorem endpoints (p q : Spot) : ∃ a, Arm p a ∧ Segment p a p ∧ Segment p a q := by
  have start (a : Spot) : Segment p a p := by
    unfold Segment OnLine eqZ both inRange
    grind
  by_cases e : p=q
  · subst q
    let a : Spot := (p.1+1,p.2)
    refine ⟨a,?_,start a,start a⟩
    unfold Arm
    apply (good_norm _ _).mpr
    simp [a,negZ,Xdiff,xx,subZ]
    grind
  · refine ⟨q,?_,start q,?_⟩
    · unfold Arm
      apply (good_norm _ _).mpr
      unfold negZ
      rw [Int.natAbs_neg]
      intro h
      have hy : Ydiff p q=0 := Int.natAbs_eq_zero.mp (by omega)
      have hx : Xdiff p q=0 := Int.natAbs_eq_zero.mp (by omega)
      unfold Ydiff subZ yy at hy
      unfold Xdiff subZ xx at hx
      exact e (Prod.ext (by grind) (by grind))
    · unfold Segment both OnLine eqZ inRange Dot addZ mulZ Ydiff Xdiff subZ negZ
      grind

theorem triple_law : TripleLaw := by
  intro w p q z
  obtain ⟨a,ha,pa,qa⟩ := endpoints p q
  obtain ⟨b,hb,_,zb⟩ := endpoints p z
  refine ⟨inMask (triple p q z),⟨1,p,a,b,by unfold positive; decide,ha,hb,?_⟩,?_⟩
  · intro r hr
    refine ⟨r,?_,?_⟩
    · simp [Cell,both,Within,leZ,mag,double,subZ,mulZ,castZ,prod]
    · simp [yes,inMask,triple] at hr
      rcases hr with h|h|h <;> subst r
      · exact Or.inl pa
      · exact Or.inl qa
      · exact Or.inr zb
  · apply (support_law _ _).mpr
    exact fun r hr => (show decide (r ∈ triple p q z) = true from decide_eq_true hr)


end OneBend
