import TwoMidpoints
namespace OptimalJoint
open SunflowerGaps OneBend BentTrial GentleTurn Clearance FiveCorners SevenGate PivotBound MovingJoint TwoMidpoints

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def Best : Nat → Nat → Spot → Spot → Spot → Prop :=
fun d e c a b => both (FieldFit d e c a b) (OnCurve (castZ d) (castZ e) c a b)

def Rails : Zed → Zed → Zed → Zed → Zed → Prop :=
fun d e t x y => both
  (eqZ (double (addZ (mulZ (YA d e) x) (mulZ (XA d e) y))) (mulZ t (LevelA d e)))
  (eqZ (double (subZ (mulZ (YB d e) x) (mulZ (XB d e) y))) (mulZ t (LevelB d e)))

def HingeAt : Zed → Zed → Zed → Zed → Zed → Prop :=
fun d e t x y => both (eqZ (mulZ (double (Rise d e)) x) (mulZ t (HX d e)))
    (eqZ (mulZ (double (Rise d e)) y) (mulZ t (HY d e)))

def Located : Zed → Zed → Zed → Nat → Spot → Prop :=
fun t x y d c => both (eqZ (mulZ t (xx c)) (mulZ (castZ d) x))
     (eqZ (mulZ t (yy c)) (mulZ (castZ d) y))

def Reached : Zed → Zed → Zed → Prop :=
fun t x y => both (ltZ zz t)
  (someN (fun d => someN (fun e => someP (fun c => someP (fun a => someP (fun b =>
    both (Best d e c a b) (Located t x y d c)))))))

def Described : Zed → Zed → Zed → Prop :=
fun t x y => both (ltZ zz t)
  (someZ (fun d => someZ (fun e => both (Domain d e) (HingeAt d e t x y))))

def ForcedLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (Best d e c a b) (Rails (castZ d) (castZ e) (castZ d) (xx c) (yy c)))))))

def MeetingLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun t => allZ (fun x => allZ (fun y =>
  imp (Domain d e) (iffP (Rails d e t x y) (HingeAt d e t x y)))))))

def AttainLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (someN (fun j => someN (fun k => both (Aligned d e j k)
     (both (eqZ (castZ j) (ScaleD d e)) (Best j k (Hinge d e) (Gold d e) (Blue d e))))))))

def TraceLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  iffP (Reached t x y) (Described t x y))))

-- Equality in the previous four-contact bound fixes both pairs.
private theorem exact_pair {X Y x y : Int} (px : 0<X) (py : 0<y)
    (ax : X ≤ x) (ay : y ≤ Y) (eq : Y*x-X*y=0) : x=X ∧ y=Y := by
  have h : Y*x=X*y := by grind
  have l := Int.mul_le_mul_of_nonneg_right ay (Int.le_of_lt px)
  have r := Int.mul_le_mul_of_nonneg_left ax (Int.le_of_lt (Int.lt_of_lt_of_le py ay))
  have sx : Y*x = Y*X := Int.le_antisymm (by rw [h,Int.mul_comm X y];exact l) r
  refine ⟨Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.lt_of_lt_of_le py ay)) sx,?_⟩
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt px)
  rw [← h,sx,Int.mul_comm X Y]

private theorem unmix {a b p q : Int} (ha : 0≤a) (hb : 0≤b) (hp : 0<p) (hq : 0<q)
    (eq : a*p+b*q=0) : a=0 ∧ b=0 := by
  have m := Int.mul_nonneg ha (Int.le_of_lt hp)
  have n := Int.mul_nonneg hb (Int.le_of_lt hq)
  constructor
  · apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hp);grind
  · apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hq);grind

private theorem equality_transfer (a b g h x y z w N K : Int)
    (first : b*x= -(a*y)) (second : h*z=g*w)
    (p : 0<a*g+b*h) (p' : 0<x*z-y*w) (d : 0<x*w+y*z)
    (hit : K*((a*h-b*g).natAbs:Int) = N*(a*g+b*h)) :
    K*(x*w+y*z) = N*(x*z-y*w) := by
  have eq : (a*h-b*g)*(x*z-y*w)=(a*g+b*h)*(x*w+y*z) := by
    have id : (a*h-b*g)*(x*z-y*w)-(a*g+b*h)*(x*w+y*z)=
        (a*x-b*y)*(h*z-g*w)-(g*z+h*w)*(b*x+a*y) := by grind
    rw [second,first,Int.sub_self,show -(a*y)+a*y=0 by grind,Int.mul_zero,Int.mul_zero] at id
    grind
  have pos : 0<a*h-b*g := by
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt p')
    rw [Int.zero_mul,eq]
    exact Int.mul_pos p d
  rw [Int.natAbs_of_nonneg (Int.le_of_lt pos)] at hit
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p)
  calc
    _ = K*((a*g+b*h)*(x*w+y*z)) := by grind
    _ = K*(a*h-b*g)*(x*z-y*w) := by rw [← eq,Int.mul_assoc]
    _ = _ := by rw [hit];grind

private theorem exact_rect (X Y Z W x y z w i j u v : Int)
    (px : 0<X) (py : 0<y) (pz : 0<Z) (pw : 0<w)
    (a : X≤x) (b : y≤Y) (c : Z≤z) (d : w≤W)
    (pos : 0<X*Z-Y*W) (fst : j*x= -(i*y)) (snd : v*z=u*w)
    (pp : 0<i*u+j*v)
    (hit : (X*Z-Y*W)*((i*v-j*u).natAbs:Int) = (X*W+Y*Z)*(i*u+j*v)) :
    (x=X ∧ y=Y) ∧ (z=Z ∧ w=W) := by
  have nx := Int.lt_of_lt_of_le px a
  have nz := Int.lt_of_lt_of_le pz c
  have ny := Int.lt_of_lt_of_le py b
  have nw := Int.lt_of_lt_of_le pw d
  have h1 := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt pz)
  have h2 := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt nx)
  have h3 := Int.mul_le_mul_of_nonneg_right d (Int.le_of_lt py)
  have h4 := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt nw)
  have xy : 0 ≤ Y*x-X*y := by
    have l := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt px)
    have r := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt ny)
    grind
  have zw : 0 ≤ W*z-Z*w := by
    have l := Int.mul_le_mul_of_nonneg_right d (Int.le_of_lt pz)
    have r := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt nw)
    grind
  have tie := equality_transfer i j u v x y z w _ _ fst snd pp (by grind)
    (Int.add_pos (Int.mul_pos nx pw) (Int.mul_pos py nz)) hit
  have eq : (X*W+Y*Z)*(x*z-y*w)-(X*Z-Y*W)*(x*w+y*z) =
      (Y*x-X*y)*(Z*z+W*w)+(W*z-Z*w)*(X*x+Y*y) := by grind
  rw [tie,Int.sub_self] at eq
  have ab := unmix xy zw (Int.add_pos (Int.mul_pos pz nz) (Int.mul_pos nw pw))
    (Int.add_pos (Int.mul_pos px nx) (Int.mul_pos ny py)) eq.symm
  exact ⟨exact_pair px py a b ab.1,exact_pair pz pw c d ab.2⟩


-- A line with distinct contact abscissas passes through their midpoint.
private theorem midpoint {c a p r : Spot}
    (arm : Arm c a) (ps : Segment c a p) (rs : Segment c a r)
    (dx : 0 < xx r-xx p) :
    (yy p-yy r)*(2*xx c-(xx p+xx r))+(xx r-xx p)*(2*yy c-(yy p+yy r))=0 := by
  let x := Xdiff c a
  let y := Ydiff c a
  have one : y*xx p-x*yy p=y*xx c-x*yy c := by
    have l := ps.1
    unfold OnLine eqZ Dot addZ mulZ negZ at l
    simp only [x,y];grind
  have two : y*xx r-x*yy r=y*xx c-x*yy c := by
    have l := rs.1
    unfold OnLine eqZ Dot addZ mulZ negZ at l
    simp only [x,y];grind
  have nx : x ≠ 0 := by
    intro h
    have hy : y=0 := by
      apply Int.eq_of_mul_eq_mul_right (Int.ne_of_gt dx)
      rw [h] at one two
      grind
    have g : Proper y (-x) := arm
    apply g
    rw [h,hy];rfl
  apply Int.eq_of_mul_eq_mul_left nx
  have u := congrArg (fun k => k*(xx r-xx c)) one
  have v := congrArg (fun k => k*(xx p-xx c)) two
  grind

private theorem box {d e : Nat} {p z : Spot} (h : InCell d e p z) :
    -(e:Int) ≤ 2*(xx z-(d:Int)*xx p) ∧ 2*(xx z-(d:Int)*xx p) ≤ e ∧
    -(e:Int) ≤ 2*(yy z-(d:Int)*yy p) ∧ 2*(yy z-(d:Int)*yy p) ≤ e := by
  obtain ⟨x,y⟩ := h
  change (((d:Int)*xx p-xx z+((d:Int)*xx p-xx z)).natAbs:Int) ≤ e at x
  change (((d:Int)*yy p-yy z+((d:Int)*yy p-yy z)).natAbs:Int) ≤ e at y
  omega



private theorem rails {d e : Nat} {c a b : Spot} (dom : Domain d e)
    (pattern : Pattern d e c a b) (pos : ltZ zz (Product c a b)) (ha : Arm c a) (hb : Arm c b)
    (hit : OnCurve d e c a b) : Rails d e d (xx c) (yy c) := by
  obtain ⟨q,start,_,finish⟩ := pattern
  obtain ⟨p,hp,ps⟩ := q west (by simp [member,west,quartet])
  obtain ⟨r,hr,rs⟩ := q northQ (by simp [member,northQ,quartet])
  obtain ⟨s,hs,ss⟩ := start
  obtain ⟨t,ht,ts⟩ := finish
  have first : Ydiff c a * (xx r-xx p) = -(Xdiff c a * (yy p-yy r)) := by
    have l := ps.1; have k := rs.1
    unfold OnLine eqZ Dot addZ mulZ negZ at l k
    grind
  have second : Ydiff c b * (xx t-xx s) = Xdiff c b * (yy t-yy s) := by
    have l := ss.1; have k := ts.1
    unfold OnLine eqZ Dot addZ mulZ negZ at l k
    grind
  have bp := box hp;have br := box hr;have bs := box hs; have bt := box ht
  simp only [west,northQ,startB,finishB,xx,yy] at bp br bs bt
  have h : (0:Int)<d ∧ 899*(d:Int)≤1396*(e:Int) ∧ (e:Int)≤d := dom
  have q1 : 0 < XA d e ∧ 0 < p.2-r.2 ∧ 0 < XB d e ∧ 0 < t.2-s.2 ∧
      XA d e ≤ r.1-p.1 ∧ p.2-r.2 ≤ YA d e ∧ XB d e ≤ t.1-s.1 ∧ t.2-s.2 ≤ YB d e := by
    unfold XA YA XB YB xA0 yA0 xB0 yB0 addZ subZ mulZ
    grind
  obtain ⟨u,v,j,k,f,g,i,l⟩ := q1
  obtain ⟨⟨ax,ay⟩,⟨bx,byy⟩⟩ := exact_rect _ _ _ _ _ _ _ _
    (Xdiff c a) (Ydiff c a) (Xdiff c b) (Ydiff c b) u v j k f g i l
    (shape_law _ _ dom).1 first second pos hit
  have m := midpoint ha ps rs (show 0 < r.1-p.1 by rw [ax];exact u)
  have n := midpoint hb ss ts (show 0 < t.1-s.1 by rw [bx];exact j)
  simp only [xx,yy] at m n
  have sx : p.1+r.1 = -379*(d:Int) := by unfold XA xA0 subZ mulZ at ax;grind
  have sy : p.2+r.2 = 308*(d:Int) := by unfold YA yA0 addZ mulZ at ay;grind
  have tx : s.1+t.1 = 874*(d:Int) := by unfold XB xB0 subZ mulZ at bx;grind
  have ty : s.2+t.2 = -1078*(d:Int) := by unfold YB yB0 addZ mulZ at byy;grind
  rw [sx,sy,ax,ay] at m
  rw [tx,ty,bx,show s.2-t.2= -YB d e by grind] at n
  unfold Rails both eqZ LevelA LevelB c308 m379 c874 c1078 xx yy double addZ subZ mulZ
  grind

private theorem below_gate {N K P D : Int} (pk : 0<K) (pr : 9*K<5*N)
    (pp : 0<P) (sm : ¬ 9*P≤5*D) : K*D<N*P := by
  have l := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge sm) pk
  have r := Int.mul_lt_mul_of_pos_right pr pp
  grind


theorem forced_law : ForcedLaw := by
  rintro d e c a b ⟨fit,hit⟩
  have dom := width_range_law _ _ _ _ _ fit
  have pos := positive_law _ _ _ _ _ fit
  have near : NearTurn c a b := by
    by_cases good : NearTurn c a b
    · exact good
    obtain ⟨pk,pr⟩ := shape_law _ _ dom
    have bad := below_gate (K:=Run d e) (N:=Rise d e) (P:=Product c a b)
      (D:=mag (Area c a b)) pk pr pos good
    exact False.elim (Int.ne_of_lt bad hit)
  have q := orientation_law _ _ _ _ _ fit near
  obtain ⟨_,⟨_,_,ha,hb,_⟩,_⟩ := fit
  rcases q with r|r
  · exact rails dom r pos ha hb hit
  · have prod : Product c b a = Product c a b := by unfold Product addZ mulZ;grind
    have det : Area c b a = -Area c a b := by unfold Area subZ mulZ;grind
    apply rails dom r (by rw [prod];exact pos) hb ha
    unfold OnCurve mag
    rw [prod,det,Int.natAbs_neg];exact hit

theorem meeting_law : MeetingLaw := by
  intro d e t x y dom
  have sep : 0 < Rise d e := by
    obtain ⟨k,r⟩ := shape_law _ _ dom
    change 0 < Run d e at k
    change 9 * Run d e < 5 * Rise d e at r
    grind
  unfold Rails HingeAt both eqZ mulZ double iffP addZ subZ
  constructor
  · rintro ⟨a,b⟩
    have f := congrArg (fun z => XB d e*z) a
    have g := congrArg (fun z => XA d e*z) b
    have i := congrArg (fun z => YB d e*z) a
    have j := congrArg (fun z => YA d e*z) b
    unfold Rise HX HY addZ subZ mulZ
    grind
  · rintro ⟨a,b⟩
    have f := congrArg (fun z => YA d e*z) a
    have g := congrArg (fun z => XA d e*z) b
    have i := congrArg (fun z => YB d e*z) a
    have j := congrArg (fun z => XB d e*z) b
    simp only [Rise,HX,HY,addZ,subZ,mulZ] at f g i j
    constructor <;> apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt sep) <;>
      unfold Rise addZ mulZ <;> grind

theorem attain_law : AttainLaw := by
  intro d e h
  have info : 0 < d ∧ 899*d ≤ 1396*e ∧ e ≤ d := h
  have pos := info.1
  have sm := info.2.2
  have en : 0 ≤ e := by grind
  have st : 0 < Stretch d e := by
    have sp := shape_law d e h
    change 0 < Run d e ∧ 9*Run d e<5*Rise d e at sp
    unfold Stretch big mulZ;grind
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
  have s : Aligned d e i j := by
    unfold Aligned eqZ mulZ castZ
    rw [di,ej];unfold ScaleD ScaleE mulZ double;grind
  refine ⟨i,j,s,di,⟨inMask GentleTurn.chosen,⟨?_,?_,ga,bl,?_⟩,Nat.le_of_eq count_seven.symm⟩,?_⟩
  · apply Int.ofNat_lt.mp
    rw [di];exact du
  · apply Int.ofNat_le.mp
    rw [di,ej];exact uv
  · intro p hp
    obtain ⟨z,b,seg⟩ := hits p (show p ∈ GentleTurn.chosen from of_decide_eq_true hp)
    refine ⟨z,?_,seg⟩
    unfold InCell castZ
    rw [di,ej];exact b

  · have r := equality_law d e h
    obtain ⟨l1,l2⟩ := rescale_law d e i j s
    unfold OnCurve eqZ mulZ at r ⊢
    unfold castZ
    unfold eqZ castZ mulZ at l1 l2
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.mul_pos pos pos))
    rw [← Int.mul_assoc,← l2,Int.mul_assoc,r,← Int.mul_assoc,l1,Int.mul_assoc]

theorem trace_law : TraceLaw := by
  intro t x y
  constructor
  · rintro ⟨pt,d,e,c,a,b,best,whereAt⟩
    have dom := width_range_law _ _ _ _ _ best.1
    have h := (meeting_law _ _ _ _ _ dom).mp (forced_law _ _ _ _ _ best)
    refine ⟨pt,d,e,dom,?_⟩
    obtain ⟨dx,dy⟩ := whereAt
    unfold eqZ mulZ castZ at dx dy
    obtain ⟨u,v⟩ := h
    unfold eqZ mulZ castZ at u v
    have p : (0:Int)<d := dom.1
    unfold HingeAt both eqZ mulZ
    constructor
    · apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p)
      rw [Int.mul_left_comm,← dx,Int.mul_left_comm,u]
      grind
    · apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt p)
      rw [Int.mul_left_comm,← dy,Int.mul_left_comm,v]
      grind
  · rintro ⟨pt,d,e,dom,h⟩
    obtain ⟨i,j,_,scale,f⟩ := attain_law d e dom
    refine ⟨pt,i,j,_,_,_,f,?_⟩
    obtain ⟨a,b⟩ := h
    unfold eqZ mulZ double at a b
    have u := congrArg (fun r => big*d*r) a
    have v := congrArg (fun r => big*d*r) b
    unfold Located both eqZ
    rw [scale]
    simp only [Hinge,xx,yy,point,ScaleD,Stretch,double,mulZ]
    grind

end OptimalJoint
