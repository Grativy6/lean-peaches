import PivotBound
namespace MovingJoint
open SunflowerGaps OneBend BentTrial GentleTurn Clearance FiveCorners SevenGate PivotBound

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def point (x y : Zed) : Spot := (x,y)
def otherQ : Spot := (-249,168)
def big : Zed := 658026
def tenZ : Zed := 10
def m379 : Zed := 379
def c308 : Zed := 308
def c874 : Zed := 874
def c1078 : Zed := 1078
def r2a : Zed := 280224
def r2b : Zed := 122598
def r57a : Zed := 1499532
def r57b : Zed := 1670502
def r54a : Zed := 94680
def r54b : Zed := 246168

def LevelA : Zed → Zed → Zed :=
fun d e => subZ (mulZ c308 (XA d e)) (mulZ m379 (YA d e))

def LevelB : Zed → Zed → Zed :=
fun d e => addZ (mulZ c874 (YB d e)) (mulZ c1078 (XB d e))

def HX : Zed → Zed → Zed :=
fun d e => addZ (mulZ (XB d e) (LevelA d e)) (mulZ (XA d e) (LevelB d e))

def HY : Zed → Zed → Zed :=
fun d e => subZ (mulZ (YB d e) (LevelA d e)) (mulZ (YA d e) (LevelB d e))

def Stretch : Zed → Zed → Zed :=
fun d e => mulZ big (Rise d e)

def ScaleD : Zed → Zed → Zed :=
fun d e => double (mulZ (Stretch d e) d)

def ScaleE : Zed → Zed → Zed :=
fun d e => double (mulZ (Stretch d e) e)

def LengthFactor : Zed → Zed → Zed :=
fun d e => mulZ tenZ (Stretch d e)

def ShiftTwo : Zed → Zed → Zed :=
fun d e => subZ (mulZ r2b e) (mulZ r2a d)

def ShiftLast : Zed → Zed → Zed :=
fun d e => subZ (mulZ r57a d) (mulZ r57b e)

def ShiftMiddle : Zed → Zed → Zed :=
fun d e => subZ (mulZ r54b e) (mulZ r54a d)

def Hinge : Zed → Zed → Spot :=
fun d e => point (mulZ (mulZ big d) (HX d e)) (mulZ (mulZ big d) (HY d e))

def Blade : Spot → Zed → Zed → Zed → Spot :=
fun c f u v => point (subZ (xx c) (mulZ f v)) (addZ (yy c) (mulZ f u))

def Gold : Zed → Zed → Spot :=
fun d e => Blade (Hinge d e) (LengthFactor d e) (YA d e) (XA d e)

def Blue : Zed → Zed → Spot :=
fun d e => Blade (Hinge d e) (LengthFactor d e) (negZ (YB d e)) (XB d e)

def Placed : Zed → Zed → Spot → Zed → Zed → Spot :=
fun d e p j k => point
   (mulZ (Rise d e) (addZ (mulZ (double (mulZ big d)) (xx p)) j))
   (mulZ (Rise d e) (addZ (mulZ (double (mulZ big d)) (yy p)) k))

def Contact : Zed → Zed → Spot → Spot → Zed → Zed → Prop :=
fun d e a p j k => both (BinaryCell (ScaleD d e) (ScaleE d e) p (Placed d e p j k))
   (Segment (Hinge d e) a (Placed d e p j k))

def Frame : Zed → Zed → Prop :=
fun d e => both (Arm (Hinge d e) (Gold d e)) (both (Arm (Hinge d e) (Blue d e))
  (allP (fun p => imp (member chosen p) (someP (fun z => both
   (BinaryCell (ScaleD d e) (ScaleE d e) p z)
   (either (Segment (Hinge d e) (Gold d e) z) (Segment (Hinge d e) (Blue d e) z)))))))

def Aligned : Zed → Zed → Nat → Nat → Prop :=
fun d e j k => eqZ (mulZ (castZ j) e) (mulZ (castZ k) d)

def AtWidthRatio : Zed → Zed → Spot → Spot → Spot → Mask → Prop :=
fun d e c a b m => someN (fun j => someN (fun k => both (Aligned d e j k) (Large j k c a b m)))

def GoldLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (both
   (Contact d e (Gold d e) west (mulZ big e) (mulZ big e))
   (both (Contact d e (Gold d e) otherQ (ShiftTwo d e) (ShiftTwo d e))
   (both (Contact d e (Gold d e) northQ (negZ (mulZ big e)) (negZ (mulZ big e)))
   (Contact d e (Gold d e) east (ShiftLast d e) (ShiftLast d e)))))))

def BlueLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (both
   (Contact d e (Blue d e) startB (mulZ big e) (negZ (mulZ big e)))
   (both (Contact d e (Blue d e) middleB (ShiftMiddle d e) (negZ (ShiftMiddle d e)))
   (Contact d e (Blue d e) finishB (negZ (mulZ big e)) (mulZ big e))))))

def FifthLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (both (ltZ (mag (ShiftTwo d e)) (mulZ big e))
   (both (ltZ (mag (ShiftMiddle d e)) (mulZ big e))
    (iffP (eqZ (mag (ShiftLast d e)) (mulZ big e)) (eqZ (mulZ minQ d) (mulZ normQ e)))))))

def FrameLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (Frame d e)))

def ConstructionLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (AtWidthRatio d e (Hinge d e) (Gold d e) (Blue d e) (inMask chosen))))

def EqualityLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (OnCurve d e (Hinge d e) (Gold d e) (Blue d e))))

private theorem domain_info {d e : Int} (h : Domain d e) :
    0 < d ∧ 0 ≤ e ∧ e ≤ d ∧ 0 < Rise d e ∧ 0 < Stretch d e ∧
    395*d ≤ XA d e ∧ 395*d ≤ XB d e ∧ 1400*Rise d e < HX d e ∧ HX d e < 1800*Rise d e := by
  change 0<d ∧ 899*d ≤ 1396*e ∧ e≤d at h
  have de : 0≤e := by grind
  have a := Int.mul_pos h.1 h.1
  have b := Int.mul_nonneg (Int.le_of_lt h.1) de
  have c := Int.mul_le_mul_of_nonneg_left h.2.2 (Int.le_of_lt h.1)
  have g := Int.mul_nonneg de de
  have f := Int.mul_le_mul_of_nonneg_right h.2.2 de
  unfold HX LevelA LevelB Stretch Rise XA YA XB YB big m379 c308 c874 c1078 xA0 yA0 xB0 yB0 addZ mulZ subZ
  grind

private theorem segment (c p : Spot) (f u v : Int) (_hf : 0<f) (hv : 0<v)
    (line : u*xx p + v*yy p = u*xx c + v*yy c)
    (xl : xx c-f*v ≤ xx p) (xr : xx p ≤ xx c) :
    Segment c (Blade c f u v) p := by
  have a : u*(xx c-xx p) = v*(yy p-yy c) := by grind
  have b : u*(xx p-(xx c-f*v)) = v*(yy c+f*u-yy p) := by grind
  have dx : 0 ≤ xx c-xx p := Int.sub_nonneg_of_le xr
  have dr : 0 ≤ xx p-(xx c-f*v) := Int.sub_nonneg_of_le xl
  have sy : (yy c ≤ yy p ∧ yy p ≤ yy c+f*u) ∨ (yy c+f*u ≤ yy p ∧ yy p ≤ yy c) := by
    by_cases g : 0 ≤ u
    · have h := Int.mul_nonneg g dx
      have k := Int.mul_nonneg g dr
      rw [a] at h;rw [b] at k
      left;constructor
      · apply Int.le_of_mul_le_mul_left _ hv
        grind
      · apply Int.le_of_mul_le_mul_left _ hv
        grind
    · have h := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt (Int.lt_of_not_ge g)) dx
      have k := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt (Int.lt_of_not_ge g)) dr
      rw [a] at h;rw [b] at k
      right;constructor
      · apply Int.le_of_mul_le_mul_left _ hv
        grind
      · apply Int.le_of_mul_le_mul_left _ hv
        grind
  refine ⟨?_,Or.inr ⟨xl,xr⟩,sy⟩
  have t := congrArg (fun r => f*r) line
  simp only [OnLine,eqZ,Dot,Blade,point,negZ,Xdiff,Ydiff,addZ,subZ,mulZ,xx,yy]
  simp only [xx,yy] at t
  grind

private theorem sign74 (x : Int) : mag (-x)=x ∨ mag (-x) = -x := by
  change ((-x).natAbs:Int)=x ∨ ((-x).natAbs:Int)= -x
  rw [Int.natAbs_neg];omega

private theorem hit {d e : Int} (dom : Domain d e) (p : Spot) (u v j k L : Int)
    (wide : 395*d ≤ v)
    (px : -510 ≤ xx p ∧ xx p ≤ 635)
    (bj : -(big*e) ≤ j ∧ j ≤ big*e)
    (bk : -(big*e) ≤ k ∧ k ≤ big*e)
    (eq : u*(2*big*d*xx p+j)+v*(2*big*d*yy p+k) = big*d*L)
    (joint : u*HX d e + v*HY d e = Rise d e*L) :
    Contact d e (Blade (Hinge d e) (LengthFactor d e) u v) p j k := by
  obtain ⟨pd,_,small,t,st,_,_,lo,hi⟩ := domain_info dom
  have pf : 0 < LengthFactor d e := by unfold LengthFactor mulZ tenZ;grind
  have pv : 0<v := by grind
  have sign : 0 < big := by decide
  have box (x z : Int) (hz : -(big*e) ≤ z ∧ z ≤ big*e) :
      mag (2*(ScaleD d e*x - Rise d e*((big*d+big*d)*x+z))) ≤ ScaleE d e := by
    have m := Int.mul_le_mul_of_nonneg_left hz.1 (Int.le_of_lt t)
    have n := Int.mul_le_mul_of_nonneg_left hz.2 (Int.le_of_lt t)
    have z0 : 2*(ScaleD d e*x - Rise d e*((big*d+big*d)*x+z)) = -(2*(Rise d e*z)) := by
      unfold ScaleD Stretch double mulZ
      grind
    rw [z0]
    have q : mag (-(2*(Rise d e*z))) = 2*(Rise d e*z) ∨ mag (-(2*(Rise d e*z))) = -(2*(Rise d e*z)) := sign74 _
    unfold ScaleE Stretch double mulZ
    grind
  constructor
  · have ax := box (xx p) j bj;have ay := box (yy p) k bk
    simp only [BinaryCell,Placed,both,leZ,point,xx,yy,double,subZ,mulZ]
    simp only [xx,yy] at ax ay
    constructor
    · rw [← Int.two_mul];exact ax
    · rw [← Int.two_mul];exact ay
  have bd := Int.mul_pos sign pd
  have hd := Int.mul_lt_mul_of_pos_left lo bd
  have hu := Int.mul_lt_mul_of_pos_left hi bd
  have ax := Int.mul_le_mul_of_nonneg_left px.1 (Int.le_of_lt bd)
  have bx := Int.mul_le_mul_of_nonneg_left px.2 (Int.le_of_lt bd)
  have sm := Int.mul_le_mul_of_nonneg_left small (Int.le_of_lt sign)
  have lx : -(1021*(big*d)) ≤ (big*d+big*d)*xx p+j := by grind
  have rx : (big*d+big*d)*xx p+j ≤ 1271*(big*d) := by grind
  have lower := Int.mul_le_mul_of_nonneg_left lx (Int.le_of_lt t)
  have upper := Int.mul_le_mul_of_nonneg_left rx (Int.le_of_lt t)
  have larger := Int.mul_le_mul_of_nonneg_left wide (Int.le_of_lt st)
  have positive := Int.mul_pos bd t
  apply segment _ _ _ _ _ pf pv
  · have c1 := congrArg (fun z => Rise d e*z) eq
    have c2 := congrArg (fun z => big*d*z) joint
    simp only [Hinge,Placed,point,xx,yy,mulZ,addZ,double] at c1 c2 ⊢
    grind
  · simp only [Hinge,Placed,point,xx,yy,mulZ,addZ,double,LengthFactor,tenZ]
    simp only [xx] at lower
    unfold Stretch mulZ at larger ⊢
    grind
  · simp only [Hinge,Placed,point,xx,yy,mulZ,addZ,double]
    simp only [xx] at upper
    grind

theorem gold_law : GoldLaw := by
  intro d e dom
  have widths := domain_info dom
  have bounds : 0<d ∧ 899*d ≤ 1396*e ∧ e≤d := dom
  have joint : YA d e*HX d e+XA d e*HY d e = Rise d e * LevelA d e := by
    unfold HX HY Rise mulZ addZ subZ;grind
  refine ⟨?_,?_,?_,?_⟩
  · refine hit dom west (YA d e) (XA d e) (big*e) (big*e) _ widths.2.2.2.2.2.1 (by decide) ?_ ?_ ?_ joint
    all_goals simp only [mulZ,addZ,subZ,big,XA,YA,LevelA,xA0,yA0,c308,m379,xx,yy,west] <;> grind
  · refine hit dom otherQ (YA d e) (XA d e) (ShiftTwo d e) (ShiftTwo d e) _ widths.2.2.2.2.2.1 (by decide) ?_ ?_ ?_ joint
    all_goals simp only [ShiftTwo,r2a,r2b,mulZ,addZ,subZ,big,XA,YA,LevelA,xA0,yA0,c308,m379,xx,yy,otherQ] <;> grind
  · refine hit dom northQ (YA d e) (XA d e) (-(big*e)) (-(big*e)) _ widths.2.2.2.2.2.1 (by decide) ?_ ?_ ?_ joint
    all_goals simp only [mulZ,addZ,subZ,big,XA,YA,LevelA,xA0,yA0,c308,m379,xx,yy,northQ] <;> grind
  · refine hit dom east (YA d e) (XA d e) (ShiftLast d e) (ShiftLast d e) _ widths.2.2.2.2.2.1 (by decide) ?_ ?_ ?_ joint
    all_goals simp only [ShiftLast,r57a,r57b,mulZ,addZ,subZ,big,XA,YA,LevelA,xA0,yA0,c308,m379,xx,yy,east] <;> grind

theorem blue_law : BlueLaw := by
  intro d e dom
  have widths := domain_info dom
  have bounds : 0<d ∧ 899*d ≤ 1396*e ∧ e≤d := dom
  have joint : (-YB d e)*HX d e+XB d e*HY d e = Rise d e * (-LevelB d e) := by
    unfold HX HY Rise mulZ addZ subZ;grind
  refine ⟨?_,?_,?_⟩
  · refine hit dom startB ((-YB d e)) (XB d e) (big*e) (-(big*e)) _ widths.2.2.2.2.2.2.1 (by decide) ?_ ?_ ?_ joint
    all_goals simp only [mulZ,addZ,subZ,big,XB,YB,LevelB,xB0,yB0,c874,c1078,xx,yy,startB] <;> grind
  · refine hit dom middleB ((-YB d e)) (XB d e) (ShiftMiddle d e) (-(ShiftMiddle d e)) _ widths.2.2.2.2.2.2.1 (by decide) ?_ ?_ ?_ joint
    all_goals simp only [ShiftMiddle,r54a,r54b,mulZ,addZ,subZ,big,XB,YB,LevelB,xB0,yB0,c874,c1078,xx,yy,middleB] <;> grind
  · refine hit dom finishB ((-YB d e)) (XB d e) (-(big*e)) (big*e) _ widths.2.2.2.2.2.2.1 (by decide) ?_ ?_ ?_ joint
    all_goals simp only [mulZ,addZ,subZ,big,XB,YB,LevelB,xB0,yB0,c874,c1078,xx,yy,finishB] <;> grind

theorem fifth_law : FifthLaw := by
  intro d e dom
  change 0<d ∧ 899*d ≤ 1396*e ∧ e≤d at dom
  have pick (x : Int) : mag x=x ∨ mag x= -x := by
    change (x.natAbs:Int)=x ∨ (x.natAbs:Int)= -x
    omega
  have a := pick (ShiftTwo d e)
  have b := pick (ShiftMiddle d e)
  have c := pick (ShiftLast d e)
  unfold both ltZ iffP eqZ minQ normQ
  simp only [ShiftTwo,ShiftLast,ShiftMiddle,r2a,r2b,r54a,r54b,r57a,r57b,mulZ,subZ,big] at a b c ⊢
  have nonneg (x : Int) : 0 ≤ mag x := Int.natCast_nonneg _
  grind

private theorem blade_arm (c : Spot) {f u v : Int} (hf : 0<f) (hv : 0<v) :
    Arm c (Blade c f u v) := by
  have neq : Xdiff c (Blade c f u v) ≠ 0 := by
    have m := Int.mul_pos hf hv
    simp only [Xdiff,Blade,xx,point,mulZ,subZ]
    grind
  intro bad
  unfold eqZ Norm mag negZ addZ zz at bad
  rw [Int.natAbs_neg] at bad
  let x := Xdiff c (Blade c f u v)
  let y := Ydiff c (Blade c f u v)
  change (y.natAbs:Int)+(x.natAbs:Int) = 0 at bad
  apply neq
  change x = 0
  have gt : 0 < x.natAbs := Int.natAbs_pos.mpr neq
  omega

theorem frame_law : FrameLaw := by
  intro d e h
  obtain ⟨pos,_,_,_,st,a,b,_⟩ := domain_info h
  have f : 0<LengthFactor d e := by unfold LengthFactor tenZ mulZ;grind
  refine ⟨blade_arm _ f (by grind : 0<XA d e),blade_arm _ f (by grind : 0<XB d e),?_⟩
  obtain ⟨g1,g2,g3,g4⟩ := gold_law d e h
  obtain ⟨b1,b2,b3⟩ := blue_law d e h
  intro p hp
  simp [member,GentleTurn.chosen,quartet] at hp
  rcases hp with r|r|r|r|r|r|r <;> subst p
  · exact ⟨_,g1.1,Or.inl g1.2⟩
  · exact ⟨_,g2.1,Or.inl g2.2⟩
  · exact ⟨_,g3.1,Or.inl g3.2⟩
  · exact ⟨_,g4.1,Or.inl g4.2⟩
  · exact ⟨_,b1.1,Or.inr b1.2⟩
  · exact ⟨_,b2.1,Or.inr b2.2⟩
  · exact ⟨_,b3.1,Or.inr b3.2⟩

theorem construction_law : ConstructionLaw := by
  intro d e h
  obtain ⟨pos,en,sm,_,st,_⟩ := domain_info h
  obtain ⟨ga,bl,hits⟩ := frame_law d e h
  have du : 0 < ScaleD d e := by
    have a := Int.mul_pos st pos
    unfold ScaleD double mulZ
    grind
  have ev : 0 ≤ ScaleE d e := by
    have a := Int.mul_nonneg (Int.le_of_lt st) en
    unfold ScaleE double mulZ
    grind
  have uv : ScaleE d e ≤ ScaleD d e := by
    have a := Int.mul_le_mul_of_nonneg_left sm (Int.le_of_lt st)
    unfold ScaleD ScaleE double mulZ
    grind
  let i := (ScaleD d e).toNat
  let j := (ScaleE d e).toNat
  have di : (i:Int) = ScaleD d e := Int.toNat_of_nonneg (Int.le_of_lt du)
  have ej : (j:Int) = ScaleE d e := Int.toNat_of_nonneg ev
  refine ⟨i,j,?_,⟨?_,?_,ga,bl,?_⟩,Nat.le_of_eq count_seven.symm⟩
  · unfold Aligned eqZ mulZ castZ
    rw [di,ej];unfold ScaleD ScaleE mulZ double;grind
  · apply Int.ofNat_lt.mp
    rw [di];exact du
  · apply Int.ofNat_le.mp
    rw [di,ej];exact uv
  · intro p hp
    obtain ⟨z,b,seg⟩ := hits p (show p ∈ GentleTurn.chosen from of_decide_eq_true hp)
    refine ⟨z,?_,seg⟩
    unfold InCell castZ
    rw [di,ej];exact b

private theorem algebra (c : Spot) (x y z w f : Int) (hp : 0 < x*w+y*z) (hf : 0<f) :
    (x*z-y*w) * mag (Area c (Blade c f y x) (Blade c f (-w) z)) =
    (x*w+y*z) * Product c (Blade c f y x) (Blade c f (-w) z) := by
  have ar : Area c (Blade c f y x) (Blade c f (-w) z) = f*f*(x*w+y*z) := by
    simp only [Area,Xdiff,Ydiff,subZ,mulZ,Blade,point,xx,yy,addZ]
    grind
  have pd : Product c (Blade c f y x) (Blade c f (-w) z) = f*f*(x*z-y*w) := by
    simp only [Product,Xdiff,Ydiff,addZ,subZ,mulZ,Blade,point,xx,yy]
    grind
  unfold mag
  rw [ar,pd,Int.natAbs_of_nonneg (Int.le_of_lt (Int.mul_pos (Int.mul_pos hf hf) hp))]
  grind

theorem equality_law : EqualityLaw := by
  intro d e dom
  obtain ⟨_,_,_,r,h,_⟩ := domain_info dom
  exact algebra _ (XA d e) (YA d e) (XB d e) (YB d e) (LengthFactor d e)
    r (by unfold LengthFactor tenZ mulZ;grind)

end MovingJoint
