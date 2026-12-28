import ThreeCorners
namespace FiveCorners
open SunflowerGaps OneBend BentTrial GentleTurn Clearance

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def startB : Spot := (239,-758)
def middleB : Spot := (363,-621)
def finishB : Spot := (635,-320)
def bRun : Zed := 551917
def bRise : Zed := 612347
def top : Zed := 419471661
def bottom : Zed := 232137350
def tenK : Zed := 10000
def slotL : Zed := 8997
def slotR : Zed := 9014
def hingeD : Zed := 239698092
def hingeX : Zed := 202579217873
def hingeY : Zed := -20654479409
def contactD : Zed := 23255988282024
def contactE : Zed := 14976456637206
def pivot5 : Spot := (19654640876474206,-2003938901219998)
def endQ : Spot := (-11853065795513637,5309853556620075)
def endB : Spot := (5565669427722339,-17635527346092795)
def up : Bool := true
def down : Bool := false

def CoreHit : Nat → Nat → Spot → Spot → Spot → Prop :=
fun d e c a p => someP (fun z => both (InCell d e p z) (Segment c a z))

def CoreSet : Nat → Nat → Spot → Spot → Mask → Prop :=
fun d e c a t => allP (fun p => imp (yes (t p)) (CoreHit d e c a p))

def Ordered : Nat → Nat → Spot → Spot → Spot → Prop :=
fun d e c a b => both (positive d) (both (below e d) (both (Arm c a) (both (Arm c b)
  (both (allP (fun p => imp (member quartet p) (CoreHit d e c a p)))
  (someM (fun t => both (CoreSet d e c b t) (below threeN (hits Away t))))))))

def FieldFit : Nat → Nat → Spot → Spot → Spot → Prop :=
fun d e c a b => someM (fun m => both (Track d e c a b m) (below sevenN (hits report m)))

def Full : Nat → Nat → Spot → Spot → Spot → Prop :=
fun d e c a b => both (FieldFit d e c a b)
  (leZ (mulZ normQ (castZ e)) (mulZ minQ (castZ d)))

def Tight : Nat → Nat → Prop :=
fun d e => eqZ (mulZ minQ (castZ d)) (mulZ normQ (castZ e))

def Erase : Spot → Field :=
fun p => filterOn Away (fun z => notB (inMask (solo p) z))

def Accept : Spot → Spot → Bool :=
fun p r => Pair up down tenK slotL slotR p r

def Trio : Mask → Prop :=
fun t => both (yes (t startB)) (both (yes (t middleB)) (yes (t finishB)))

def CrossPair : Nat → Nat → Spot → Spot → Prop :=
fun d e p r => both (InCell d e startB p) (InCell d e finishB r)

def Slash : Nat → Nat → Spot → Spot → Prop :=
fun d e p r => both
  (both (eqZ (double (subZ (xx p) (mulZ (castZ d) (xx startB)))) (castZ e))
        (eqZ (double (subZ (yy p) (mulZ (castZ d) (yy startB)))) (negZ (castZ e))))
  (both (eqZ (double (subZ (xx r) (mulZ (castZ d) (xx finishB)))) (negZ (castZ e)))
        (eqZ (double (subZ (yy r) (mulZ (castZ d) (yy finishB)))) (castZ e)))

def Locked : Nat → Spot → Prop :=
fun d c => both (eqZ (mulZ hingeD (xx c)) (mulZ hingeX (castZ d)))
  (eqZ (mulZ hingeD (yy c)) (mulZ hingeY (castZ d)))

def Cost : Spot → Spot → Spot → Prop :=
fun c a b => both (ltZ zz (Product c a b))
  (leZ (mulZ bottom (mag (Area c a b))) (mulZ top (Product c a b)))

def Optimal : Spot → Spot → Spot → Prop :=
fun c a b => both (ltZ zz (Product c a b))
  (eqZ (mulZ bottom (mag (Area c a b))) (mulZ top (Product c a b)))

def Pins : Nat → Nat → Spot → Spot → Spot → Prop :=
fun d e c a b => both (Locked d c) (both
  (eqZ (mulZ qY (Ydiff c a)) (negZ (mulZ qX (Xdiff c a))))
  (both (eqZ (mulZ bRun (Ydiff c b)) (mulZ bRise (Xdiff c b)))
  (both (CoreHit d e c b middleB) (someP (fun p => someP (fun r =>
    both (Segment c b p) (both (Segment c b r) (Slash d e p r))))))))

def BinaryCell : Zed → Zed → Spot → Spot → Prop :=
fun d e p z => both
  (leZ (mag (double (subZ (mulZ d (xx p)) (xx z)))) e)
  (leZ (mag (double (subZ (mulZ d (yy p)) (yy z)))) e)

def Certificate : Zed → Zed → Spot → Spot → Spot → Prop :=
fun d e c a b => both (ltZ zz d) (both (leZ zz e) (both (leZ e d)
  (both (eqZ (mulZ minQ d) (mulZ normQ e)) (both (Arm c a) (both (Arm c b)
  (allP (fun p => imp (member chosen p) (someP (fun z => both (BinaryCell d e p z)
    (either (Segment c a z) (Segment c b z)))))))))))

def CanOpen : Zed → Zed → Prop :=
fun n k => someN (fun d => someN (fun e => someP (fun c => someP (fun a => someP (fun b =>
  both (Full d e c a b) (leZ (mulZ n (Product c a b)) (mulZ k (mag (Area c a b)))))))))

def ExactWidthLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (Full d e c a b) (Tight d e))))))

def AssignmentLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (FieldFit d e c a b) (either (Ordered d e c a b) (Ordered d e c b a)))))))

def ScreenLaw : Prop :=
both (yes (NoTriple Accept (Erase startB)))
 (both (yes (NoTriple Accept (Erase middleB))) (yes (NoTriple Accept (Erase finishB))))

def NamesLaw : Prop :=
allM (fun t =>
  imp (below threeN (hits Away t)) (imp
    (allP (fun p => allP (fun r => imp (yes (t p)) (imp (yes (t r)) (yes (Accept p r))))))
    (Trio t)))

def SpanPairLaw : Prop :=
allN (fun d => allN (fun e => allP (fun p => allP (fun r =>
  imp (positive d) (imp (Tight d e) (imp (CrossPair d e p r)
    (both (ltZ zz (Xdiff p r))
      (both (leZ (mulZ bRun (Ydiff p r)) (mulZ bRise (Xdiff p r)))
        (imp (eqZ (mulZ bRun (Ydiff p r)) (mulZ bRise (Xdiff p r))) (Slash d e p r))))))))))

def AngleLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (Full d e c a b) (Cost c a b))))))

def RigidityLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (Full d e c a b) (imp (Optimal c a b)
    (either (Pins d e c a b) (Pins d e c b a))))))))

def LiftLaw : Prop :=
allZ (fun u => allZ (fun v => allP (fun c => allP (fun a => allP (fun b =>
  imp (Certificate u v c a b)
    (someN (fun d => someN (fun e => both (Full d e c a b)
      (both (eqZ (castZ d) u) (eqZ (castZ e) v))))))))))

def ContactLaw : Prop :=
Certificate contactD contactE pivot5 endQ endB

def RatioLaw : Prop :=
Optimal pivot5 endQ endB

def AttainedLaw : Prop :=
someN (fun d => someN (fun e => someP (fun c => someP (fun a => someP (fun b =>
  both (Full d e c a b) (Optimal c a b))))))

def BudgetLaw : Prop :=
allZ (fun n => allZ (fun k =>
  imp (ltZ zz k) (iffP (CanOpen n k) (leZ (mulZ bottom n) (mulZ top k)))))

def RefundLaw : Prop :=
both (ltZ (mulZ bottom (mag (Area winnerJoint winnerTipA winnerTipB)))
          (mulZ top (Product winnerJoint winnerTipA winnerTipB)))
  (ltZ (mulZ rho top) (mulZ kappa bottom))

theorem exact_width_law : ExactWidthLaw := by
  rintro d e c a b ⟨⟨m,tr,many⟩,hi⟩
  exact Int.le_antisymm (width_law d e ⟨m,⟨c,a,b,tr⟩,many⟩) hi

private theorem outwards {d e : Nat} {c a p : Spot} (small : below e d)
    (hit : CoreHit d e c a p) : Reach d c a p := by
  obtain ⟨z,⟨x,y⟩,seg⟩ := hit
  refine ⟨z,⟨?_,?_⟩,seg⟩
  · exact Int.le_trans x (Int.ofNat_le.mpr (show e ≤ 1*d by rw [Nat.one_mul];exact small))
  · exact Int.le_trans y (Int.ofNat_le.mpr (show e ≤ 1*d by rw [Nat.one_mul];exact small))

private theorem loosen {d e : Nat} {c a : Spot} {s : Mask} (small : below e d)
    (sv : CoreSet d e c a s) : Serves d c a s :=
  fun p h => outwards small (sv p h)

-- Keep the actual inset contacts when assigning the two arms.
private theorem assign {d e : Nat} {c a b : Spot} {m : Mask}
    (h : Track d e c a b m) (l : Field) :
    ∃ s t, CoreSet d e c a s ∧ CoreSet d e c b t ∧ Inside l m (Joint s t) := by
  classical
  let s : Mask := fun p => decide (CoreHit d e c a p)
  let t : Mask := fun p => decide (CoreHit d e c b p)
  refine ⟨s,t,fun _ e => of_decide_eq_true e,fun _ e => of_decide_eq_true e,?_⟩
  intro p _ hp
  obtain ⟨z,hz,i⟩ := h.2.2.2.2 p hp
  unfold yes Joint orB
  rw [Bool.or_eq_true]
  rcases i with ha|hb
  · exact Or.inl (decide_eq_true (show CoreHit d e c a p from ⟨z,hz,ha⟩))
  · exact Or.inr (decide_eq_true (show CoreHit d e c b p from ⟨z,hz,hb⟩))


-- Local instances of private counting lemmas from GentleTurn.
private theorem lineOf {d : Nat} {c a : Spot} {s : Mask}
    (pos : positive d) (arm : Arm c a) (served : Serves d c a s) : OneLine 1 s := by
  obtain ⟨u,v,h,g,sub⟩ := arm_law 1 d c a pos arm
  refine ⟨u,v,h,g,?_⟩
  intro p hp
  obtain ⟨z,box,seg⟩ := served p hp
  exact sub p (box_law _ _ _ _ _ _ _ box seg.1)

private theorem reverse_inside (l : Field) (s t : Mask)
    (inside : Inside l s t) (ord : hits l t ≤ hits l s) : Inside l t s := by
  induction l with
  | nil => intro p hp; cases hp
  | cons p r ih =>
    have sub : Inside r s t := fun z hz => inside z (List.mem_cons_of_mem p hz)
    have le : hits r s ≤ hits r t := inclusion_law _ _ _ sub
    have e : s p = t p := by
      have hp := inside p (List.mem_cons_self ..)
      unfold hits at le ord
      unfold imp yes at hp
      cases a : s p <;> cases b : t p <;> simp [a,b] at hp ord ⊢
      omega
    have small : hits r t ≤ hits r s := by
      unfold hits at ord ⊢
      cases a : s p <;> simp [a,← e] at ord <;> exact ord
    intro z hz
    rcases List.mem_cons.mp hz with same|tail
    · subst z; exact fun h => e.symm ▸ h
    · exact ih sub small z tail

private theorem subtract_key (l : Field) (m s t k : Mask) (sub : Inside l s k)
    (bothHit : Inside l m (Joint s t)) :
    hits l m ≤ hits l k + hits (filterOn l (fun p => notB (k p))) t := by
  let remn : Mask := fun p => t p && notB (k p)
  have z : Inside l m (Joint k remn) := by
    intro p hp hm
    have j := bothHit p hp hm
    have sk := sub p hp
    unfold Joint yes orB at j ⊢
    unfold yes at sk
    unfold remn notB
    cases e : k p <;> simp [e] at sk ⊢
    exact (Bool.or_eq_true _ _ ▸ j : s p=true ∨ t p=true).resolve_left sk
  have hm := inclusion_law _ _ _ z
  have joint := accounting_law l k remn
  unfold filterOn hits
  rw [List.filter_filter]
  change hits l m ≤ hits l k + hits l remn
  unfold below at hm
  unfold same plus at joint
  omega

private theorem group_role {d e : Nat} {c a b : Spot} {m s t : Mask}
    (pos : positive d) (small : below e d) (ha : Arm c a) (hb : Arm c b)
    (sa : CoreSet d e c a s) (tb : CoreSet d e c b t) (cov : Inside report m (Joint s t))
    (seven : 7 ≤ hits report m) (four : 4 ≤ hits report s) : Ordered d e c a b := by
  have sub : Inside report s (inMask quartet) := by
    rcases scarce s (lineOf pos ha (loosen small sa)) with small|yesQ
    · change hits report s ≤ 3 at small; omega
    · exact yesQ
  have rev := reverse_inside _ _ _ sub (by rw [marked]; exact four)
  have incl : every quartet (inMask report) = true := by rfl
  refine ⟨pos,small,ha,hb,?_,t,tb,?_⟩
  · intro p hp
    have hr := List.all_eq_true.mp incl p hp
    exact sa p (rev p (show p ∈ report from of_decide_eq_true hr) (decide_eq_true (show p ∈ quartet from hp)))
  · have le := subtract_key _ _ _ _ _ sub cov
    rw [marked] at le
    change hits report m ≤ 4 + hits Away t at le
    change 3 ≤ hits Away t
    omega

theorem assignment_law : AssignmentLaw := by
  rintro d e c a b ⟨m,tr,big⟩
  obtain ⟨s,t,sa,tb,cov⟩ := assign tr report
  obtain ⟨pos,small,ha,hb,_⟩ := tr
  change 7 ≤ hits report m at big
  by_cases h : 4 ≤ hits report s
  · exact Or.inl (group_role pos small ha hb sa tb cov big h)
  have count := accounting_law report s t
  have le := inclusion_law _ _ _ cov
  unfold same plus at count
  unfold below at le
  have gt : 4 ≤ hits report t := by omega
  apply Or.inr
  apply group_role pos small hb ha tb sa _ big gt
  intro p hp hm
  have z := cov p hp hm
  unfold yes Joint orB at z ⊢
  rw [Bool.or_comm]
  exact z


-- Private interval tools repeated verbatim from the pinned GentleTurn.
private theorem restrict_count {l : Field} {t k : Mask} (h : ∀ p, yes (t p) → yes (k p)) :
    hits (filterOn l k) t = hits l t := by
  unfold hits filterOn
  rw [List.filter_filter]
  have he : (fun x => t x && k x) = t := by
    funext x
    cases e : t x with
    | false => rfl
    | true => exact (h x e)
  rw [he]

private theorem deviation71 {w d : Nat} (u v : Zed) {p r : Spot} (cell : Cell w d p r) :
    (2*((d:Int)*Dot u v p-Dot u v r)).natAbs ≤ w*d*(u.natAbs+v.natAbs) := by
  let X := double ((d:Int)*xx p-xx r)
  let Y := double ((d:Int)*yy p-yy r)
  have hx : X.natAbs ≤ w*d := Int.ofNat_le.mp cell.1
  have hy : Y.natAbs ≤ w*d := Int.ofNat_le.mp cell.2
  have eq : 2*((d:Int)*Dot u v p-Dot u v r) = u*X+v*Y := by
    unfold Dot addZ mulZ X Y double
    grind
  rw [eq]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
    (Nat.le_of_eq (by grind))

private theorem projected71 {w d : Nat} (pos : positive d) {p r q s : Spot} {u v : Zed}
    (pr : Cell w d p r) (qs : Cell w d q s) (e : Dot u v r ≤ Dot u v s) :
    LowerEdge w u v p q := by
  have lo := Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr (deviation71 u v pr))
  have hv := deviation71 u v qs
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

private theorem triple_free {l : Field} {t : Mask} {ok : Spot → Spot → Bool}
    (test : allLater (fun p => allLater (fun q r =>
        orB (notB (ok p q)) (every r (fun z => notB (andB (ok p z) (ok q z)))))) l = true)
    (pair : ∀ p q, yes (t p) → yes (t q) → yes (ok p q)) :
    hits l t ≤ 2 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons p l ih =>
    rw [allLater,Bool.and_eq_true] at test
    unfold hits
    rw [List.filter_cons]
    split
    · rename_i hp
      suffices small : hits l t ≤ 1 from Nat.succ_le_succ small
      have first := test.1
      clear test ih
      induction l with
      | nil => exact Nat.zero_le _
      | cons q l ih =>
        rw [allLater,Bool.and_eq_true] at first
        unfold hits
        rw [List.filter_cons]
        split
        · rename_i hq
          have pq : ok p q = true := pair p q hp hq
          have rule := first.1
          simp only [orB,notB,pq,Bool.not_true,Bool.false_or] at rule
          have none : ∀ z ∈ l, ¬ t z = true := by
            intro z hz tz
            have e := List.all_eq_true.mp rule z hz
            have pz : ok p z = true := pair p z hp tz
            have qz : ok q z = true := pair q z hq tz
            simp [andB,pz,qz] at e
          have empty : l.filter t = [] := List.filter_eq_nil_iff.mpr none
          rw [empty];exact Nat.le_refl _
        · exact ih first.2
    · exact ih test.2

private theorem as_sign (i : Bool) {u : Int} (pos : 0 ≤ u) :
    mag (eitherSign i u) = u := by
  cases i
  · change ((-u).natAbs : Int) = u
    rw [Int.natAbs_neg,Int.natAbs_of_nonneg pos]
  · exact Int.natAbs_of_nonneg pos

private theorem check_edge {i j : Bool} {u v r g h : Int} {p q : Spot}
    (hr : 0 < r) (hv : 0 ≤ v) (arc : Arc u v r g h)
    (le : LowerEdge 1 (eitherSign i u) (eitherSign j v) p q) :
    yes (Test i j r g h p q) := by
  have hu : 0 < u := arc.1
  have initial : leZ (addZ (mulZ u (Bias i (Xdiff q p))) (mulZ v (Bias j (Ydiff q p)))) zz := by
    unfold LowerEdge leZ Norm at le
    rw [as_sign i (Int.le_of_lt hu),as_sign j hv] at le
    unfold Dot addZ mulZ castZ at le
    unfold leZ Bias whole Xdiff Ydiff zz subZ addZ mulZ
    cases i <;> cases j <;> simp only [eitherSign,Bool.false_eq_true,ite_false,ite_true] at le ⊢ <;> grind
  have hyp := interval_law r g h u v _ _ arc hr initial
  unfold yes Test orB
  rw [Bool.or_eq_true]
  exact Or.elim hyp (fun x => Or.inl (decide_eq_true x)) (fun x => Or.inr (decide_eq_true x))

private theorem block {t : Mask} {i j : Bool} {u v r g h : Int}
    (many : 3 ≤ hits Away t) (hr : 0 < r) (hv : 0 ≤ v)
    (side : Side (eitherSign i u) (eitherSign j v) t)
    (tested : yes (EmptyTriangle i j r g h)) : ¬ Arc u v r g h := by
  intro arc
  have live : ∀ p, yes (t p) → yes (Test i j r g h p (tag i west east)) := by
    intro p hp
    apply check_edge hr hv arc
    apply side _ hp
    right
    cases i <;> simp [member,tag,west,east,quartet]
  have close : ∀ p q, yes (t p) → yes (t q) → yes (Pair i j r g h p q) := by
    intro p q hp hq
    unfold yes Pair andB
    rw [Bool.and_eq_true]
    exact ⟨check_edge hr hv arc (side p hp q (Or.inl hq)),
      check_edge hr hv arc (side q hq p (Or.inl hp))⟩
  have le : hits (Live i j r g h) t ≤ 2 := triple_free tested close
  unfold Live at le
  rw [restrict_count live] at le
  omega

private theorem second_slope {x y : Int} {t : Mask} (hx : 0 < x) (many : 3 ≤ hits Away t)
    (e : Side y (-x) t ∨ Side (-y) x t) : -3*x ≤ y ∧ 395*y ≤ 439*x := by
  have a (i : Bool) := sweep_law i
  simp only [yes,SplitSweep,andB,Bool.and_eq_true] at a
  constructor
  · by_cases good : -3*x ≤ y
    · exact good
    have arc : Arc (-y) x tripleSlope zz whole := by
      unfold Arc both ltZ leZ whole zz tripleSlope mulZ; grind
    exfalso
    rcases e with e|e
    · have f : Side (eitherSign false (-y)) (eitherSign false x) t := by
        simp [eitherSign,e]
      exact block many (by decide : (0:Int)<tripleSlope) (Int.le_of_lt hx) f (a false).1 arc
    · exact block (i:=true) (j:=true) (u:=-y) many (by decide : (0:Int)<tripleSlope)
        (Int.le_of_lt hx) e (a true).1 arc
  · by_cases good : 395*y ≤ 439*x
    · exact good
    exfalso
    have fail (i : Bool) (f : Side (eitherSign i y) (eitherSign (notB i) x) t) : False := by
      have chk := (a i).2
      have stop {g h : Zed} (s : EmptyTriangle i (notB i) steep g h = true) :
          ¬ Arc y x steep g h := block many (by decide : (0:Int)<steep) (Int.le_of_lt hx) f s
      have s1 := stop chk.1
      have s2 := stop chk.2.1
      have s3 := stop chk.2.2
      simp only [Arc,both,ltZ,leZ,zz,steep,slope,double,addZ,mulZ] at s1 s2 s3
      grind
    rcases e with e|e
    · exact fail true e
    · exact fail false e

private theorem along {d : Nat} {c a p q : Spot} (pos : positive d)
    (rp : Reach d c a p) (rq : Reach d c a q) :
    LowerEdge 1 (Ydiff c a) (-Xdiff c a) p q := by
  obtain ⟨z,hz,iz⟩ := rp
  obtain ⟨r,hr,ir⟩ := rq
  have t : Dot (Ydiff c a) (-Xdiff c a) z = Dot (Ydiff c a) (-Xdiff c a) c := iz.1
  have s : Dot (Ydiff c a) (-Xdiff c a) r = Dot (Ydiff c a) (-Xdiff c a) c := ir.1
  exact projected71 pos hz hr (Int.le_of_eq (t.trans s.symm))


theorem screen_law : ScreenLaw := by
  exact ⟨by rfl,by rfl,by rfl⟩

private theorem forced {t : Mask} (p : Spot) (many : 3 ≤ hits Away t)
    (ok : ∀ a b, yes (t a) → yes (t b) → yes (Accept a b))
    (test : yes (NoTriple Accept (Erase p))) : yes (t p) := by
  by_cases f : yes (t p)
  · exact f
  have eq : ∀ x, yes (t x) → yes (notB (inMask (solo p) x)) := by
    intro x h
    have ne : x ≠ p := fun a => f (a ▸ h)
    simp [yes,notB,inMask,solo,ne]
  have le : hits (Erase p) t ≤ 2 := triple_free test ok
  unfold Erase at le
  rw [restrict_count eq] at le
  omega

theorem names_law : NamesLaw := by
  intro t count ok
  exact ⟨forced _ count ok screen_law.1, forced _ count ok screen_law.2.1, forced _ count ok screen_law.2.2⟩

private theorem box {d e : Nat} {p z : Spot} (h : InCell d e p z) :
    -(e:Int) ≤ 2*(xx z-(d:Int)*xx p) ∧ 2*(xx z-(d:Int)*xx p) ≤ e ∧
    -(e:Int) ≤ 2*(yy z-(d:Int)*yy p) ∧ 2*(yy z-(d:Int)*yy p) ≤ e := by
  obtain ⟨x,y⟩ := h
  change (((d:Int)*xx p-xx z+((d:Int)*xx p-xx z)).natAbs:Int) ≤ e at x
  change (((d:Int)*yy p-yy z+((d:Int)*yy p-yy z)).natAbs:Int) ≤ e at y
  omega


theorem span_pair_law : SpanPairLaw := by
  rintro d e p r pos eq ⟨hp,hr⟩
  have bp := box hp
  have br := box hr
  change (899:Int)*d = 1396*e at eq
  change 0 < d at pos
  simp only [startB,finishB,xx,yy] at bp br
  simp only [both,ltZ,zz,leZ,imp,eqZ,bRun,bRise,Slash,negZ,mulZ,Xdiff,Ydiff,subZ,double,castZ,xx,yy,startB,finishB]
  have hD : (0:Int)< d := Int.ofNat_lt.mpr pos
  grind

private theorem q_line {d e : Nat} {c a b : Spot} (ord : Ordered d e c a b)
    (tight : Tight d e) :
    1133 * Ydiff c a = -(263 * Xdiff c a) ∧
    2 * (263 * xx c + 1133 * yy c) = 249287 * (d:Int) := by
  obtain ⟨pos,_,arm,_,reach,_⟩ := ord
  obtain ⟨p,ph,ps⟩ := reach west (by simp [member,west,quartet])
  obtain ⟨q,qh,qs⟩ := reach northQ (by simp [member,northQ,quartet])
  obtain ⟨r,rh,rs⟩ := reach east (by simp [member,east,quartet])
  let u := Ydiff c a
  let v := -Xdiff c a
  have p0 : Dot u v p = Dot u v c := ps.1
  have q0 : Dot u v q = Dot u v c := qs.1
  have r0 : Dot u v r = Dot u v c := rs.1
  change (899:Int)*d = 1396*e at tight
  have h : ThreeCorners.Holds d e p q r u v := ⟨pos,by apply Int.ofNat_inj.mp;rw [Int.natCast_mul,Int.natCast_mul];exact tight,arm,ph,qh,rh,
    p0.trans q0.symm,p0.trans r0.symm⟩
  have dir := ThreeCorners.slope _ _ _ _ _ _ _ h
  have off := (ThreeCorners.corners _ _ _ _ _ _ _ h).1
  have nz : u ≠ 0 := by
    intro bad
    have badV : v = 0 := by rw [bad] at dir; grind
    have g : Proper u v := arm
    apply g
    rw [bad,badV]; rfl
  have eq : 263*xx p+1133*yy p = 263*xx c+1133*yy c := by
    unfold Dot addZ mulZ at p0
    apply Int.eq_of_mul_eq_mul_left nz
    grind
  simp only [ThreeCorners.AtOffset,west,xx,yy] at off
  simp only [xx,yy] at eq
  constructor
  · change 1133 * Ydiff c a = 263 * (-Xdiff c a) at dir
    rw [Int.mul_neg] at dir;exact dir
  · unfold xx yy; grind

private def TwoPins (d e : Nat) (c b : Spot) : Prop :=
  CoreHit d e c b middleB ∧ ∃ p r, Segment c b p ∧ Segment c b r ∧ Slash d e p r

-- A contender for the sharp opening must use all three named second-arm cells.
private theorem contender {d e : Nat} {c b : Spot} {z w : Int} {t : Mask}
    (pos : positive d) (eq : Tight d e) (sv : CoreSet d e c b t)
    (many : 3 ≤ hits Away t) (hz : 0 < z) (coarse : 395*w ≤ 439*z)
    (pair : ∀ p q, yes (t p) → yes (t q) → LowerEdge 1 w (-z) p q)
    (straight : ∀ p r, Segment c b p → Segment c b r → w*Xdiff p r = z*Ydiff p r)
    (bid : 612347*z ≤ 551917*w) :
    551917*w = 612347*z ∧ TwoPins d e c b := by
  have arc : Arc w z tenK slotL slotR := by
    unfold Arc both ltZ leZ zz mulZ tenK slotL slotR
    grind
  have step (p q : Spot) (hp : yes (t p)) (hq : yes (t q)) :
      yes (Test up down tenK slotL slotR p q) :=
    check_edge (by decide : (0:Int)<tenK) (Int.le_of_lt hz) arc (pair p q hp hq)
  have allB := names_law t many (fun p q hp hq =>
    Bool.and_eq_true_iff.mpr ⟨step p q hp hq,step q p hq hp⟩)
  obtain ⟨p,ph,ps⟩ := sv _ allB.1
  obtain ⟨r,rh,rs⟩ := sv _ allB.2.2
  obtain ⟨dx,dy,pin⟩ := span_pair_law d e p r pos eq ⟨ph,rh⟩
  change 0 < Xdiff p r at dx
  change 551917 * Ydiff p r ≤ 612347 * Xdiff p r at dy
  have a := Int.mul_le_mul_of_nonneg_right bid (Int.le_of_lt dx)
  have b1 := Int.mul_le_mul_of_nonneg_left dy (Int.le_of_lt hz)
  have c1 := straight p r ps rs
  have cc : 551917*w*Xdiff p r = z*(551917*Ydiff p r) := by
    rw [Int.mul_assoc,c1,Int.mul_left_comm]
  have dd : 612347*z*Xdiff p r = z*(612347*Xdiff p r) := by grind
  rw [cc,dd] at a
  have e1 := Int.le_antisymm b1 a
  constructor
  · apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt dx)
    rw [cc,dd,e1]
  · refine ⟨sv _ allB.2.1,p,r,ps,rs,pin ?_⟩
    change 551917 * Ydiff p r = 612347 * Xdiff p r
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hz) e1

private theorem turn_algebra {x y z w : Int} (xpos : 0<x) (zpos : 0<z)
    (first : 1133*y = -(263*x)) (lower : -3*z ≤ w) (bound : 551917*w ≤ 612347*z) :
    0 < x*z+y*w ∧ 232137350*((x*w-y*z).natAbs:Int) ≤ 419471661*(x*z+y*w) ∧
     (232137350*((x*w-y*z).natAbs:Int) = 419471661*(x*z+y*w) → 551917*w = 612347*z) := by
  have a := Int.mul_le_mul_of_nonneg_left lower (Int.le_of_lt xpos)
  have b := Int.mul_le_mul_of_nonneg_left bound (Int.le_of_lt xpos)
  have h := Int.mul_pos xpos zpos
  have l : -3*(x*z) ≤ x*w := by grind
  have r : 551917*(x*w) ≤ 612347*(x*z) := by grind
  have y1 : 1133*(y*z) = -(263*(x*z)) := by grind
  have y2 : 1133*(y*w) = -(263*(x*w)) := by grind
  have sign : ((x*w-y*z).natAbs:Int) = x*w-y*z ∨ ((x*w-y*z).natAbs:Int) = -(x*w-y*z) := by omega
  refine ⟨?_,?_,?_⟩
  · grind
  · grind
  · intro eq
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt xpos)
    grind

private theorem meet {d e : Nat} {c b : Spot} (tight : Tight d e)
    (first : 2 * (263 * xx c + 1133 * yy c) = 249287 * (d:Int))
    (nz : Xdiff c b ≠ 0) (second : 551917 * Ydiff c b = 612347 * Xdiff c b)
    (pins : TwoPins d e c b) : Locked d c := by
  obtain ⟨_,p,_,ps,_,hp,_⟩ := pins
  have through : Ydiff c b * xx p - Xdiff c b * yy p =
      Ydiff c b * xx c - Xdiff c b * yy c := by
    have line := ps.1
    unfold OnLine eqZ Dot addZ mulZ negZ at line
    grind
  have level : 612347*xx p-551917*yy p = 612347*xx c-551917*yy c := by
    apply Int.eq_of_mul_eq_mul_left nz
    grind
  change (899:Int)*d = 1396*e at tight
  simp only [both,eqZ,double,subZ,mulZ,castZ,negZ,startB] at hp
  change (xx p - (d:Int)*239 + (xx p - (d:Int)*239) = e ∧ yy p - (d:Int)*(-758) + (yy p - (d:Int)*(-758)) = -(e:Int)) at hp
  have levelB : 612347*xx c - 551917*yy c = 565078902*(d:Int) := by grind
  unfold Locked both eqZ mulZ castZ hingeD hingeX hingeY
  grind

private theorem forward {d e : Nat} {c b : Spot} {t : Mask} {x y z w : Int}
    (pos : positive d) (eq : Tight d e) (sv : CoreSet d e c b t) (many : 3 ≤ hits Away t)
    (hx : 0 < x) (hz : 0 < z) (first : 1133*y = -(263*x))
    (rough : -3*z ≤ w ∧ 395*w ≤ 439*z)
    (pair : ∀ p q, yes (t p) → yes (t q) → LowerEdge 1 w (-z) p q)
    (straight : ∀ p r, Segment c b p → Segment c b r → w*Xdiff p r = z*Ydiff p r) :
    0 < x*z+y*w ∧ 232137350*((x*w-y*z).natAbs:Int) ≤ 419471661*(x*z+y*w) ∧
    (232137350*((x*w-y*z).natAbs:Int) = 419471661*(x*z+y*w) →
      551917*w = 612347*z ∧ TwoPins d e c b) := by
  have f := contender pos eq sv many hz rough.2 pair straight
  have limit : 551917*w ≤ 612347*z := by
    by_cases k : 612347*z ≤ 551917*w
    · exact Int.le_of_eq (f k).1
    · exact Int.le_of_lt (Int.lt_of_not_ge k)
  obtain ⟨p,a,s⟩ := turn_algebra hx hz first rough.1 limit
  exact ⟨p,a,fun h => f (Int.le_of_eq (s h).symm)⟩

private theorem resolve {d e : Nat} {c a b : Spot} (ord : Ordered d e c a b)
    (tight : Tight d e) : Cost c a b ∧ (Optimal c a b → Pins d e c a b) := by
  obtain ⟨dir,level⟩ := q_line ord tight
  obtain ⟨pos,small,ha,hb,Q,t,sv,many⟩ := ord
  have relaxed := loosen small sv
  have role : Role d c a b :=
    ⟨pos,ha,hb,fun p h => outwards small (Q p h),t,relaxed,many⟩
  have sg := common_side_law _ _ _ _ role
  obtain ⟨s,k,edge⟩ := GentleTurn.edge_law _ _ _ _ role
  let x := Xdiff c a
  let y := Ydiff c a
  let z := Xdiff c b
  let w := Ydiff c b
  change 0 < x*z at sg
  change 1133*y = -(263*x) at dir
  change Side w (-z) s ∨ Side (-w) z s at edge
  have pair (p q : Spot) (hp : yes (t p)) (hq : yes (t q)) : LowerEdge 1 w (-z) p q :=
    along pos (relaxed _ hp) (relaxed _ hq)
  have straight (p r : Spot) (hp : Segment c b p) (hr : Segment c b r) :
      w*Xdiff p r = z*Ydiff p r := by
    have l : Dot w (-z) p = Dot w (-z) r :=
      (show Dot w (-z) p = Dot w (-z) c from hp.1).trans
        (show Dot w (-z) r = Dot w (-z) c from hr.1).symm
    unfold Dot addZ mulZ at l
    unfold Xdiff Ydiff subZ
    grind
  have nz : z ≠ 0 := fun ez => by rw [ez,Int.mul_zero] at sg;exact (Int.lt_irrefl _) sg
  suffices joint : 0 < x*z+y*w ∧ 232137350*((x*w-y*z).natAbs:Int) ≤ 419471661*(x*z+y*w) ∧
      (232137350*((x*w-y*z).natAbs:Int) = 419471661*(x*z+y*w) →
        551917*w = 612347*z ∧ TwoPins d e c b) by
    refine ⟨⟨joint.1,joint.2.1⟩,fun h => ?_⟩
    obtain ⟨pin,other⟩ := joint.2.2 h.2
    exact ⟨meet tight level nz pin other,dir,pin,other⟩
  by_cases h : 0 < z
  · have j : 0 < x := by
      by_cases e : x ≤ 0
      · exact False.elim ((Int.not_le_of_gt sg) (Int.mul_nonpos_of_nonpos_of_nonneg e (Int.le_of_lt h)))
      · exact Int.lt_of_not_ge e
    exact forward pos tight sv many j h dir (second_slope h k edge) pair straight
  · have r : z < 0 := by grind
    have j : x < 0 := by
      by_cases e : 0 ≤ x
      · exact False.elim ((Int.not_le_of_gt sg) (Int.mul_nonpos_of_nonneg_of_nonpos e (Int.le_of_lt r)))
      · exact Int.lt_of_not_ge e
    have alt : Side (-w) (-(-z)) s ∨ Side (-(-w)) (-z) s := by
      rw [Int.neg_neg,Int.neg_neg]
      exact Or.symm edge
    have paired (p q : Spot) (hp : yes (t p)) (hq : yes (t q)) : LowerEdge 1 (-w) (-(-z)) p q := by
      have l := pair q p hq hp
      unfold LowerEdge leZ Dot Norm mag addZ mulZ castZ at l ⊢
      simp only [Int.natAbs_neg] at l ⊢
      grind
    have st (p r : Spot) (hp : Segment c b p) (hr : Segment c b r) :
        (-w)*Xdiff p r = (-z)*Ydiff p r := by
      rw [Int.neg_mul,Int.neg_mul,straight p r hp hr]
    have flip := forward (x:=-x) (y:=-y) (z:=-z) (w:=-w) pos tight sv many
      (by grind) (by grind) (by grind) (second_slope (by grind) k alt) paired st
    simp only [Int.neg_mul_neg] at flip
    simpa only [Int.mul_neg,Int.neg_inj] using flip

private theorem swap {c a b : Spot} : Product c b a = Product c a b ∧
    mag (Area c b a) = mag (Area c a b) := by
  have h : Area c b a = -Area c a b := by unfold Area subZ mulZ;grind
  exact ⟨by unfold Product addZ mulZ;grind,by unfold mag;rw [h,Int.natAbs_neg]⟩

theorem angle_law : AngleLaw := by
  intro d e c a b h
  have t := exact_width_law _ _ _ _ _ h
  rcases assignment_law _ _ _ _ _ h.1 with q|q
  · exact (resolve q t).1
  · have z := (resolve q t).1
    unfold Cost at z
    rw [(swap (c:=c) (a:=a) (b:=b)).1,(swap (c:=c) (a:=a) (b:=b)).2] at z
    exact z

theorem rigidity_law : RigidityLaw := by
  intro d e c a b h opt
  have t := exact_width_law _ _ _ _ _ h
  rcases assignment_law _ _ _ _ _ h.1 with q|q
  · exact Or.inl ((resolve q t).2 opt)
  · right
    apply (resolve q t).2
    unfold Optimal
    rw [(swap (c:=c) (a:=a) (b:=b)).1,(swap (c:=c) (a:=a) (b:=b)).2]
    exact opt

-- The explicit certificate uses binary integers in both systems. Lift it
-- to the original natural denominator and exactly the original Track.
theorem lift_law : LiftLaw := by
  rintro u v c a b ⟨pu,pv,small,q,ha,hb,ok⟩
  change 0 < u at pu
  change 0 ≤ v at pv
  change v ≤ u at small
  have du := Int.toNat_of_nonneg (Int.le_of_lt pu)
  have ev := Int.toNat_of_nonneg pv
  refine ⟨u.toNat,v.toNat,⟨⟨inMask GentleTurn.chosen,⟨by
    apply Int.ofNat_lt.mp
    rw [du];exact pu,by
    apply Int.ofNat_le.mp
    rw [du,ev];exact small,ha,hb,?_⟩,Nat.le_of_eq count_seven.symm⟩,?_⟩,du,ev⟩
  · intro p hp
    obtain ⟨z,hz,hseg⟩ := ok p (show p ∈ GentleTurn.chosen from of_decide_eq_true hp)
    refine ⟨z,?_,hseg⟩
    unfold InCell castZ
    rw [du,ev]
    exact hz
  · unfold leZ castZ
    rw [du,ev]
    exact Int.le_of_eq (Eq.symm q)

theorem contact_law : ContactLaw := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · unfold ltZ;decide
  · unfold leZ;decide
  · unfold leZ;decide
  · unfold eqZ;decide
  · unfold Arm Proper deny eqZ;decide
  · unfold Arm Proper deny eqZ;decide
  intro p hp
  simp [member,GentleTurn.chosen,quartet] at hp
  rcases hp with h|h|h|h|h|h|h <;> subst p
  · refine ⟨(-11853065795513637,5309853556620075),?_,Or.inl ?_⟩
    · unfold BinaryCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(-5794297782437595,3903449331166413),?_,Or.inl ?_⟩
    · unfold BinaryCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(3039046236626541,1852990834243317),?_,Or.inl ?_⟩
    · unfold BinaryCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(14495968928019555,-806471361552237),?_,Or.inl ?_⟩
    · unfold BinaryCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(5565669427722339,-17635527346092795),?_,Or.inr ?_⟩
    · unfold BinaryCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(8443052005293756,-14443096982055948),?_,Or.inr ?_⟩
    · unfold BinaryCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(14760064330766637,-7434428021929077),?_,Or.inr ?_⟩
    · unfold BinaryCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide

theorem ratio_law : RatioLaw := by
  unfold RatioLaw Optimal both ltZ eqZ
  decide

theorem attained_law : AttainedLaw := by
  obtain ⟨d,e,f,_⟩ := lift_law _ _ _ _ _ contact_law
  exact ⟨d,e,_,_,_,f,ratio_law⟩

theorem budget_law : BudgetLaw := by
  intro n k hk
  change 0<k at hk
  constructor
  · rintro ⟨d,e,c,a,b,h,claim⟩
    obtain ⟨pos,bound⟩ := angle_law _ _ _ _ _ h
    have l := Int.mul_le_mul_of_nonneg_left claim (by decide : 0≤bottom)
    have r := Int.mul_le_mul_of_nonneg_left bound (Int.le_of_lt hk)
    unfold leZ mulZ at l r ⊢
    apply Int.le_of_mul_le_mul_right _ (show 0 < Product c a b from pos)
    calc
      _ = bottom * (n*Product c a b) := by grind
      _ ≤ bottom * (k*mag (Area c a b)) := l
      _ = k * (bottom*mag (Area c a b)) := by grind
      _ ≤ k * (top*Product c a b) := r
      _ = _ := by grind
  · intro claim
    obtain ⟨d,e,c,a,b,h,pos,eq⟩ := attained_law
    refine ⟨d,e,c,a,b,h,?_⟩
    unfold leZ mulZ at claim ⊢
    unfold eqZ mulZ at eq
    apply Int.le_of_mul_le_mul_left _ (show 0 < bottom by decide)
    calc
      _ = (bottom*n)*Product c a b := by grind
      _ ≤ (top*k)*Product c a b := Int.mul_le_mul_of_nonneg_right claim (Int.le_of_lt pos)
      _ = k * (top*Product c a b) := by grind
      _ = k * (bottom*mag (Area c a b)) := by rw [eq]
      _ = _ := by grind

theorem refund_law : RefundLaw := by
  unfold RefundLaw both ltZ
  decide

end FiveCorners
