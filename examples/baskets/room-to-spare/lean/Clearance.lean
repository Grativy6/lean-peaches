import GentleTurn
namespace Clearance
open SunflowerGaps OneBend BentTrial GentleTurn

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def late1 : Spot := (99,426)
def late2 : Spot := (369,199)
def late3 : Spot := (569,34)
def zeroZ : Zed := 0
def minQ : Zed := 899
def normQ : Zed := 1396
def minB : Zed := 425
def normB : Zed := 431
def gain : Zed := 497
def base : Zed := 2792
def oldGain : Zed := 3
def oldBase : Zed := 431
def strictN (a b : Nat) := a<b
def qX : Zed := 263
def qY : Zed := 1133
def truncA : Nat := 178
def truncB : Nat := 179
def truncD : Nat := 1000

def Margin : Nat → Nat → Nat → Nat → Prop :=
fun n k d e => below (plus (prod (prod two n) d) (prod k e)) (prod k d)

def Beyond : Nat → Nat → Nat → Nat → Prop :=
fun n k d e => strictN (plus (prod (prod two n) d) (prod k e)) (prod k d)

def InCell : Nat → Nat → Spot → Spot → Prop :=
fun d e p z => both
  (leZ (mag (double (subZ (mulZ (castZ d) (xx p)) (xx z)))) (castZ e))
  (leZ (mag (double (subZ (mulZ (castZ d) (yy p)) (yy z)))) (castZ e))

def Track : Nat → Nat → Spot → Spot → Spot → Mask → Prop :=
fun d e c a b m => both (positive d) (both (below e d)
  (both (Arm c a) (both (Arm c b) (allP (fun p => imp (yes (m p))
    (someP (fun z => both (InCell d e p z)
      (either (Segment c a z) (Segment c b z)))))))))

def BendAt : Nat → Nat → Mask → Prop :=
fun d e m => someP (fun c => someP (fun a => someP (fun b => Track d e c a b m)))

def Enough : Nat → Nat → Prop :=
fun d e => someM (fun m => both (BendAt d e m) (below sevenN (hits report m)))

def Affordable : Nat → Nat → Prop :=
fun n k => someN (fun d => someN (fun e => both (Enough d e) (Margin n k d e)))

def Spare : Nat → Nat → Prop :=
fun n k => someN (fun d => someN (fun e => both (Enough d e) (Beyond n k d e)))

def ForGroup : Mask → Nat → Nat → Prop :=
fun m n k => someN (fun d => someN (fun e => both (BendAt d e m) (Margin n k d e)))

def LineMask : Zed → Zed → Zed → Zed → Mask :=
fun u v h t p => smaller (mag (subZ (double (Dot u v p)) h)) t

def Narrow : Nat → Nat → Mask → Prop :=
fun d e s => someZ (fun u => someZ (fun v => someZ (fun h => someZ (fun t =>
  both (Proper u v) (both (eqZ (mulZ (castZ d) t) (mulZ (castZ e) (Norm u v)))
  (Nested s (LineMask u v h t)))))))

def TwoNarrow : Nat → Nat → Mask → Prop :=
fun d e m => someM (fun s => someM (fun t =>
  both (Narrow d e s) (both (Narrow d e t) (Nested m (Joint s t)))))

def Forced : Mask → Mask → Mask → Prop :=
fun m s t => both (Nested (inMask quartet) s)
   (allP (fun p => imp (member report p) (imp (yes (m p))
      (imp (deny (member quartet p)) (yes (t p))))))

def AtWidth : Nat → Nat → Zed → Zed → Prop :=
fun d e a b => leZ (mulZ a (castZ d)) (mulZ b (castZ e))

def AtPrice : Nat → Nat → Zed → Zed → Prop :=
fun n k a b => leZ (mulZ b (castZ n)) (mulZ a (castZ k))

def UnderPrice : Nat → Nat → Zed → Zed → Prop :=
fun n k a b => ltZ (mulZ b (castZ n)) (mulZ a (castZ k))

def Binds : Zed → Zed → Zed → Zed → Field → Prop :=
fun u v h t l => allP (fun p => imp (member l p) (yes (LineMask u v h t p)))

def ProjectionLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun p => allP (fun z => allZ (fun u => allZ (fun v => 
  imp (InCell d e p z) (imp (OnLine u v c z)
   (yes (LineMask (mulZ (castZ d) u) (mulZ (castZ d) v)
     (double (Dot u v c)) (mulZ (castZ e) (Norm u v)) p))))))))))

def ExtensionLaw : Prop :=
allN (fun d => allN (fun e => allM (fun m => 
  imp (BendAt d e m) (TwoNarrow d e m))))

def ForcingLaw : Prop :=
allN (fun d => allN (fun e => allM (fun m => 
  imp (positive d) (imp (below e d) (imp (TwoNarrow d e m)
    (imp (below sevenN (hits report m)) (someM (fun s => someM (fun t =>
      both (Narrow d e s) (both (Narrow d e t) (Forced m s t)))))))))))

def SpanLaw : Prop :=
allZ (fun u => allZ (fun v => allZ (fun h => allZ (fun r => 
  imp (Binds u v h r quartet) (leZ (mulZ minQ (Norm u v)) (mulZ normQ r))))))

def DirectionLaw : Prop :=
allZ (fun u => allZ (fun v => allZ (fun h => allZ (fun r => 
  imp (Binds u v h r quartet) (imp (eqZ (mulZ minQ (Norm u v)) (mulZ normQ r))
  (eqZ (mulZ qY u) (mulZ qX v)))))))

def WidthLaw : Prop :=
allN (fun d => allN (fun e => 
  imp (Enough d e) (AtWidth d e minQ normQ)))

def EarlierWidthLaw : Prop :=
allN (fun d => allN (fun e => 
  imp (BendAt d e (inMask seven)) (AtWidth d e minB normB)))

def MaximumLaw : Prop :=
allN (fun n => allN (fun k => 
  imp (positive k) (iffP (Affordable n k) (AtPrice n k gain base))))

def StrictLaw : Prop :=
allN (fun n => allN (fun k => 
  imp (positive k) (iffP (Spare n k) (UnderPrice n k gain base))))

def SameSevenLaw : Prop :=
allN (fun n => allN (fun k => 
  imp (positive k) (iffP (ForGroup (inMask chosen) n k) (AtPrice n k gain base))))

def FirstSevenLaw : Prop :=
allN (fun n => allN (fun k => 
  imp (positive k) (iffP (ForGroup (inMask seven) n k) (AtPrice n k oldGain oldBase))))

def ThousandthsLaw : Prop :=
both (Affordable truncA truncD) (deny (Affordable truncB truncD))

theorem projection_law : ProjectionLaw := by
  intro d e c p z u v cell line
  let X := double ((d:Int)*xx p-xx z)
  let Y := double ((d:Int)*yy p-yy z)
  have hx : X.natAbs ≤ e := Int.ofNat_le.mp cell.1
  have hy : Y.natAbs ≤ e := Int.ofNat_le.mp cell.2
  have he : subZ (double (Dot (mulZ (castZ d) u) (mulZ (castZ d) v) p)) (double (Dot u v c)) = u*X+v*Y := by
    unfold OnLine eqZ at line
    rw [← line]
    unfold X Y double subZ Dot mulZ addZ castZ
    grind
  unfold yes LineMask smaller
  rw [decide_eq_true_eq,he]
  unfold Norm addZ mag mulZ castZ
  rw [← Int.natCast_add,← Int.natCast_mul,Int.ofNat_le]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
    (Nat.le_of_eq (by grind))

private theorem norm_scale (d : Nat) (u v : Zed) :
    Norm (mulZ (castZ d) u) (mulZ (castZ d) v) = (d:Int)*Norm u v := by
  unfold Norm addZ mag mulZ castZ
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natCast_mul,Int.natCast_mul]
  grind

private theorem ribbon {d : Nat} (pos : positive d) (e : Nat) (u v h : Zed) (g : Proper u v) :
    Narrow d e (LineMask (mulZ (castZ d) u) (mulZ (castZ d) v) h
      (mulZ (castZ e) (Norm u v))) := by
  refine ⟨_,_,_,_,scale_law d u v pos g,?_,fun _ hp => hp⟩
  unfold eqZ
  rw [norm_scale]
  unfold mulZ castZ
  grind

theorem extension_law : ExtensionLaw := by
  rintro d e m ⟨c,a,b,pos,_,ha,hb,ok⟩
  refine ⟨_,_,ribbon pos e _ _ (double (Dot (Ydiff c a) (negZ (Xdiff c a)) c)) ha,
    ribbon pos e _ _ (double (Dot (Ydiff c b) (negZ (Xdiff c b)) c)) hb,?_⟩
  intro p hp
  obtain ⟨z,box,seg⟩ := ok p hp
  unfold yes Joint orB
  rw [Bool.or_eq_true]
  rcases seg with a1|b1
  · exact Or.inl (projection_law _ _ _ _ _ _ _ box a1.1)
  · exact Or.inr (projection_law _ _ _ _ _ _ _ box b1.1)

private theorem usable {d e : Nat} {s : Mask} (pos : positive d) (small : below e d)
    (slim : Narrow d e s) : OneLine 1 s := by
  obtain ⟨u,v,h,t,g,scale,sub⟩ := slim
  have bound : t ≤ Norm u v := by
    apply Int.le_of_mul_le_mul_left _ (show (0:Int)<d from Int.ofNat_lt.mpr pos)
    change (d:Int)*t=(e:Int)*Norm u v at scale
    rw [scale]
    have nn : 0 ≤ Norm u v := Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr small) nn
  refine ⟨u,v,h,g,?_⟩
  intro p hp
  have inside := sub p hp
  unfold yes LineMask smaller at inside
  unfold yes Band smaller mulZ castZ
  rw [decide_eq_true_eq,Int.natCast_one,Int.one_mul]
  exact Int.le_trans (of_decide_eq_true inside) bound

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


private theorem order_masks {d e : Nat} {m s t : Mask} (pos : positive d) (small : below e d)
    (a : Narrow d e s) (sub : Nested m (Joint s t)) (big : 4 ≤ hits report s) :
    Forced m s t := by
  have incl : Inside report s (inMask quartet) := by
    rcases scarce s (usable pos small a) with low|inc
    · change hits report s ≤ 3 at low; omega
    · exact inc
  have rev := reverse_inside _ _ _ incl (by rw [marked];exact big)
  have all : every quartet (inMask report) = true := by rfl
  constructor
  · intro p hp
    have e : p ∈ quartet := of_decide_eq_true hp
    have mem := List.all_eq_true.mp all p e
    exact rev p (show p ∈ report from of_decide_eq_true mem) hp
  · intro p hp hm no
    have h := sub p hm
    unfold yes Joint orB at h
    rw [Bool.or_eq_true] at h
    exact h.elim (fun x => False.elim (no (show p ∈ quartet from of_decide_eq_true (incl p hp x)))) id

theorem forcing_law : ForcingLaw := by
  rintro d e m pos small ⟨s,t,a,b,sub⟩ big
  by_cases four : 4 ≤ hits report s
  · exact ⟨s,t,a,b,order_masks pos small a sub four⟩
  have le := inclusion_law report m (Joint s t) (fun p _ => sub p)
  have eq := accounting_law report s t
  unfold same plus at eq
  unfold below at le
  change 7 ≤ hits report m at big
  refine ⟨t,s,b,a,order_masks pos small b ?_ (by omega)⟩
  intro p hp
  have h := sub p hp
  unfold yes Joint orB at h ⊢
  rw [Bool.or_comm];exact h

private theorem bound_proj {u v h r : Zed} {p : Spot} (inLine : yes (LineMask u v h r p)) :
    (-r:Int) ≤ 2*(u*xx p+v*yy p)-h ∧ 2*(u*xx p+v*yy p)-h ≤ (r:Int) := by
  unfold yes LineMask smaller at inLine
  have le := of_decide_eq_true inLine
  unfold mag subZ double Dot addZ mulZ at le
  have a := Int.le_natAbs (a:=u*xx p+v*yy p+(u*xx p+v*yy p)-h)
  have b := Int.le_natAbs (a:=-(u*xx p+v*yy p+(u*xx p+v*yy p)-h))
  rw [Int.natAbs_neg] at b
  grind

private theorem q_data {u v h r : Zed} (hit : Binds u v h r quartet) :
    (641*u-148*v ≤ r ∧ -(641*u-148*v) ≤ r) ∧
    (-492*u+115*v ≤ r ∧ -(-492*u+115*v) ≤ r) := by
  have w := bound_proj (hit west (by simp [member,west,quartet]))
  have c := bound_proj (hit northQ (by simp [member,northQ,quartet]))
  have e := bound_proj (hit east (by simp [member,east,quartet]))
  change -r ≤ 2*(u*(-510)+v*228)-h ∧ 2*(u*(-510)+v*228)-h ≤ r at w
  change -r ≤ 2*(u*131+v*80)-h ∧ 2*(u*131+v*80)-h ≤ r at c
  change -r ≤ 2*(u*623+v*(-35))-h ∧ 2*(u*623+v*(-35))-h ≤ r at e
  grind

theorem span_law : SpanLaw := by
  intro u v h r hit
  have box := q_data hit
  change (899:Int)*((u.natAbs:Int)+(v.natAbs:Int)) ≤ 1396*r
  have us : (u.natAbs:Int)=u ∨ (u.natAbs:Int) = -u := by omega
  have vs : (v.natAbs:Int)=v ∨ (v.natAbs:Int) = -v := by omega
  grind

theorem direction_law : DirectionLaw := by
  intro u v h r hit exactWidth
  have box := q_data hit
  change (899:Int)*((u.natAbs:Int)+(v.natAbs:Int)) = 1396*r at exactWidth
  change (1133:Int)*u = 263*v
  have us : (u.natAbs:Int)=u ∨ (u.natAbs:Int) = -u := by omega
  have vs : (v.natAbs:Int)=v ∨ (v.natAbs:Int) = -v := by omega
  grind

private theorem t_data {u v h r : Zed}
    (p : yes (LineMask u v h r late1)) (q : yes (LineMask u v h r late2))
    (s : yes (LineMask u v h r late3)) :
    425*((u.natAbs:Int)+(v.natAbs:Int)) ≤ 431*r := by
  have a := bound_proj p
  have b := bound_proj q
  have c := bound_proj s
  change -r ≤ 2*(u*99+v*426)-h ∧ 2*(u*99+v*426)-h ≤ r at a
  change -r ≤ 2*(u*369+v*199)-h ∧ 2*(u*369+v*199)-h ≤ r at b
  change -r ≤ 2*(u*569+v*34)-h ∧ 2*(u*569+v*34)-h ≤ r at c
  have us : (u.natAbs:Int)=u ∨ (u.natAbs:Int) = -u := by omega
  have vs : (v.natAbs:Int)=v ∨ (v.natAbs:Int) = -v := by omega
  grind

private theorem cancellation {d e : Nat} {u v r a b : Zed} (g : Proper u v)
    (scale : eqZ (mulZ (castZ d) r) (mulZ (castZ e) (Norm u v)))
    (lo : leZ (mulZ a (Norm u v)) (mulZ b r)) : AtWidth d e a b := by
  have pos : (0:Int)<Norm u v := by
    have nn : 0 ≤ Norm u v := Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    change Norm u v ≠ 0 at g
    grind
  have le := Int.mul_le_mul_of_nonneg_left lo (Int.natCast_nonneg d)
  unfold eqZ mulZ castZ at scale
  unfold mulZ at le
  unfold AtWidth leZ mulZ castZ
  apply Int.le_of_mul_le_mul_right _ pos
  calc
    _ = (d:Int)*(a*Norm u v) := by grind
    _ ≤ (d:Int)*(b*r) := le
    _ = b*(d*r) := by grind
    _ = b*(e*Norm u v) := by rw [scale]
    _ = _ := by grind

theorem width_law : WidthLaw := by
  rintro d e ⟨m,bend,big⟩
  have pair := extension_law d e m bend
  obtain ⟨_,_,_,pos,small,_⟩ := bend
  obtain ⟨s,t,⟨u,v,h,r,g,scale,sub⟩,_,cover,_⟩ := forcing_law _ _ _ pos small pair big
  apply cancellation g scale
  apply span_law u v h r
  exact fun p hp => sub p (cover p (decide_eq_true (show p ∈ quartet from hp)))

theorem earlier_width_law : EarlierWidthLaw := by
  intro d e bend
  have pair := extension_law d e _ bend
  obtain ⟨_,_,_,pos,small,_⟩ := bend
  obtain ⟨s,t,_,⟨u,v,h,r,g,scale,sub⟩,_,other⟩ :=
    forcing_law _ _ _ pos small pair (Nat.le_of_eq round_count.symm)
  apply cancellation g scale
  exact t_data
    (sub _ (other late1 (by unfold member; decide) (by unfold yes; decide) (by unfold deny member; decide)))
    (sub _ (other late2 (by unfold member; decide) (by unfold yes; decide) (by unfold deny member; decide)))
    (sub _ (other late3 (by unfold member; decide) (by unfold yes; decide) (by unfold deny member; decide)))

def winnerJoint : Spot := (2360066,-240682)
def winnerTipA : Spot := (-1423021,637475)
def winnerTipB : Spot := (667818,-2116870)

theorem winning_track : Track 2792 1798 winnerJoint winnerTipA winnerTipB (inMask chosen) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold positive;decide
  · unfold below;decide
  · unfold Arm Proper deny eqZ;decide
  · unfold Arm Proper deny eqZ;decide
  intro p hp
  simp [yes,inMask,GentleTurn.chosen,quartet] at hp
  rcases hp with h|h|h|h|h|h|h <;> subst p
  · refine ⟨(-1423021,637475),?_,Or.inl ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(-695635,468629),?_,Or.inl ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(364853,222461),?_,Or.inl ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(1740315,-96821),?_,Or.inl ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(667818,-2116870),?_,Or.inr ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(1013370,-1733758),?_,Or.inr ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(1772048,-892615),?_,Or.inr ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide

theorem winning_corner : Area winnerJoint winnerTipA winnerTipB ≠ 0 := by decide

theorem winning_fit : BendAt 2792 1798 (inMask chosen) := ⟨_,_,_,winning_track⟩

def earlierJoint : Spot := (569248,-37169)
def earlierTipA : Spot := (-439256,196948)
def earlierTipB : Spot := (84913,366787)

theorem original_track : Track 862 850 earlierJoint earlierTipA earlierTipB (inMask seven) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold positive;decide
  · unfold below;decide
  · unfold Arm Proper deny eqZ;decide
  · unfold Arm Proper deny eqZ;decide
  intro p hp
  simp [yes,inMask,seven,quartet] at hp
  rcases hp with h|h|h|h|h|h|h <;> subst p
  · refine ⟨(-439256,196948),?_,Or.inl ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(-214640,144805),?_,Or.inl ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(112904,68768),?_,Or.inl ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(537328,-29759),?_,Or.inl ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(490053,28883),?_,Or.inr ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(318503,171963),?_,Or.inr ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(84913,366787),?_,Or.inr ?_⟩
    · unfold InCell both leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide

theorem original_corner : Area earlierJoint earlierTipA earlierTipB ≠ 0 := by decide

theorem original_fit : BendAt 862 850 (inMask seven) := ⟨_,_,_,original_track⟩

private theorem full_order : Enough 2792 1798 :=
  ⟨inMask chosen,winning_fit,Nat.le_of_eq count_seven.symm⟩

private theorem best_width {d e : Nat} (h : AtWidth d e minQ normQ) : 899*d ≤ 1396*e := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natCast_mul]
  exact h

private theorem rate {k n : Nat} : AtPrice n k gain base ↔ 2792*n ≤ 497*k := by
  unfold AtPrice leZ mulZ castZ gain base
  rw [← Int.ofNat_le (m:=2792*n) (n:=497*k),Int.natCast_mul,Int.natCast_mul]
  exact Iff.rfl

private theorem below_rate {k n : Nat} : UnderPrice n k gain base ↔ 2792*n < 497*k := by
  unfold UnderPrice ltZ mulZ castZ gain base
  rw [← Int.ofNat_lt (n:=2792*n) (m:=497*k),Int.natCast_mul,Int.natCast_mul]
  exact Iff.rfl

private theorem earlier_rate {k n : Nat} : AtPrice n k oldGain oldBase ↔ 431*n ≤ 3*k := by
  unfold AtPrice leZ mulZ castZ oldGain oldBase
  rw [← Int.ofNat_le (m:=431*n) (n:=3*k),Int.natCast_mul,Int.natCast_mul]
  exact Iff.rfl

private theorem positive_fit {d e : Nat} (h : Enough d e) : 0 < d := by
  obtain ⟨_,⟨_,_,_,hd,_⟩,_⟩ := h
  exact hd

private theorem balance {d e n k : Nat} (h : 899*d ≤ 1396*e)
    (price : 2*n*d+k*e ≤ k*d) : d*(2792*n) ≤ d*(497*k) := by
  have x := Nat.mul_le_mul_left k h
  have y := Nat.mul_le_mul_left 1396 price
  grind

theorem maximum_law : MaximumLaw := by
  intro n k _
  rw [show iffP = Iff from rfl, rate]
  constructor
  · rintro ⟨d,e,h,p⟩
    exact Nat.le_of_mul_le_mul_left (balance (best_width (width_law d e h)) p) (positive_fit h)
  · intro b
    refine ⟨2792,1798,full_order,?_⟩
    change 2*n*2792+k*1798 ≤ k*2792
    omega

theorem strict_law : StrictLaw := by
  intro n k _
  unfold iffP
  rw [below_rate]
  constructor
  · rintro ⟨d,e,h,p⟩
    have x := Nat.mul_le_mul_left k (best_width (width_law d e h))
    change 2*n*d+k*e < k*d at p
    have y := Nat.mul_lt_mul_of_pos_left p (by decide : 0 < 1396)
    have b : d*(2792*n) < d*(497*k) := by grind
    exact Nat.lt_of_mul_lt_mul_left b
  · intro b
    refine ⟨2792,1798,full_order,?_⟩
    change 2*n*2792+k*1798 < k*2792
    omega

theorem same_seven_law : SameSevenLaw := by
  intro n k pos
  constructor
  · rintro ⟨d,e,h,p⟩
    exact (maximum_law n k pos).mp ⟨d,e,⟨_,h,Nat.le_of_eq count_seven.symm⟩,p⟩
  · intro a
    have b := rate.mp a
    refine ⟨2792,1798,winning_fit,?_⟩
    change 2*n*2792+k*1798 ≤ k*2792
    omega

theorem first_seven_law : FirstSevenLaw := by
  intro n k _
  unfold iffP
  rw [earlier_rate]
  constructor
  · rintro ⟨d,e,h,p⟩
    have a := earlier_width_law d e h
    have b : 425*d ≤ 431*e := by
      apply Int.ofNat_le.mp
      rw [Int.natCast_mul,Int.natCast_mul]
      exact a
    have x := Nat.mul_le_mul_left k b
    change 2*n*d+k*e ≤ k*d at p
    have y := Nat.mul_le_mul_left 431 p
    obtain ⟨_,_,_,pos,_⟩ := h
    apply Nat.le_of_mul_le_mul_left _ (show 0<d from pos)
    grind
  · intro b
    refine ⟨862,850,original_fit,?_⟩
    change 2*n*862+k*850 ≤ k*862
    omega

theorem thousandths_law : ThousandthsLaw := by
  have pos : positive truncD := by unfold positive;decide
  exact ⟨(maximum_law _ _ pos).mpr (rate.mpr (by decide)),fun h =>
    (by decide : ¬2792*truncB ≤ 497*truncD) (rate.mp ((maximum_law _ _ pos).mp h))⟩


end Clearance
