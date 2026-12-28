namespace TenGuard
open Lean.Grind Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {K : Type} [CommRing K]
abbrev Zed := Int
abbrev Band := Int × Int
def lo (i : Band) := i.1
def hi (i : Band) := i.2
def iv (a b : Int) : Band := (a,b)
def ltI (a b : Int) := a < b
def addI (a b : Int) := a+b
def subI (a b : Int) := a-b
def mulI (a b : Int) := a*b
def unitI : Int := 1
abbrev XY (K : Type) := K × K
def x (p : XY K) := p.1
def y (p : XY K) := p.2
def pair (a b : K) : XY K := (a,b)


def zx (p : XY Zed) := p.1
def zy (p : XY Zed) := p.2
abbrev Rect := XY Band
def rect (x y : Band) : Rect := (x,y)
def bx (r : Rect) := r.1
def byy (r : Rect) := r.2
def checkI (a b : Zed) := decide (a<b)
def zeroI : Int := 0
def andB (p q : Bool) := p && q
def yes (p : Bool) := p=true

def dx (p q : XY K) :=
  x q - x p

def dy (p q : XY K) :=
  y q - y p

def dk (p q : XY K) :=
  dx p q - dy p q

def turn (p q r : XY K) :=
  dx q r * dy p q - dx p q * dy q r

def firstW (p q r s t : XY K) :=
  turn p r t * turn q r s

def secondW (p q r s t : XY K) :=
  turn p q r * turn r s t

def diff (p q : XY K) :=
  pair (dx p q) (dy p q)

def triple (a b c : XY K) :=
  y a*y a*(x b*y c - x c*y b) - x a*(y b*y b*y c - y c*y c*y b)
  + y a*(y b*y b*x c - y c*y c*x b)

def xy (p : XY K) :=
  x p * y p

def minor (a b c d : XY K) :=
  xy a * triple b c d - xy b * triple a c d + xy c * triple a b d - xy d * triple a b c

def lead (p q r s t : XY K) :=
  secondW p q r s t * (dy p t * dy q s) - firstW p q r s t * (dy p q * dy s t)

def along (p q r s t : XY K) :=
  secondW p q r s t * (dk p t * dk q s) - firstW p q r s t * (dk p q * dk s t)

def tailQ (p q r s t : XY K) :=
  secondW p q r s t * (dx p t * dx q s) - firstW p q r s t * (dx p q * dx s t)

def mix (p q r s t : XY K) :=
  along p q r s t - lead p q r s t - tailQ p q r s t

def linX (p q r s t : XY K) :=
  secondW p q r s t * turn p q s * dy p t - firstW p q r s t * turn p s t * dy p q

def linY (p q r s t : XY K) :=
  firstW p q r s t * turn p s t * dx p q - secondW p q r s t * turn p q s * dx p t

def evalQ (a b c d e : K) (z : XY K) :=
  a*x z*x z + b*x z*y z + c*y z*y z + d*x z + e*y z

def conic (p q r s t z : XY K) :=
  evalQ (lead p q r s t) (mix p q r s t) (tailQ p q r s t) (linX p q r s t)
        (linY p q r s t) (diff p z)

def deltaQ (a b c : K) :=
  b*b - (a+a)*(c+c)

def detQ (a b c d e : K) :=
  a*e*e - b*d*e + c*d*d

def fullDet (p q r s t : XY K) :=
  detQ (lead p q r s t) (mix p q r s t) (tailQ p q r s t) (linX p q r s t) (linY p q r s t)

def areaProduct (p q r s t : XY K) :=
  firstW p q r s t * secondW p q r s t * turn p q t * turn p q s *
    turn p s t * turn q s t * (firstW p q r s t + secondW p q r s t)

def pencil (p q r s t z : XY K) :=
  firstW p q r s t * turn p q z * turn t s z +
    secondW p q r s t * turn p t z * turn q s z

def unitBox (n : Zed) :=
  iv (subI n unitI) (addI n unitI)

def minusBox (a b : Band) :=
  iv (subI (lo a) (hi b)) (subI (hi a) (lo b))

def productBox (a b : Band) :=
  iv (mulI (lo a) (lo b)) (mulI (hi a) (hi b))

def boxX (p q : Rect) :=
  minusBox (bx q) (bx p)

def boxY (p q : Rect) :=
  minusBox (byy q) (byy p)

def boxK (p q : Rect) :=
  minusBox (boxX p q) (boxY p q)

def boxTurn (p q r : Rect) :=
  minusBox (productBox (boxX q r) (boxY p q)) (productBox (boxX p q) (boxY q r))

def tilt (p q : XY K) :=
  dk p q - dy p q

def testRay (p q r s t : XY K) :=
  secondW p q r s t * (tilt p t * tilt q s) - firstW p q r s t * (tilt p q * tilt s t)

def boxTilt (p q : Rect) :=
  minusBox (boxK p q) (boxY p q)

def rayStep (p q : XY K) :=
  dy p q - (tilt p q + tilt p q)

def probeQ (p q r s t : XY K) :=
  secondW p q r s t * (rayStep p t * rayStep q s) - firstW p q r s t * (rayStep p q * rayStep s t)

def boxStep (p q : Rect) :=
  minusBox (minusBox (boxY p q) (boxTilt p q)) (boxTilt p q)

def positiveI (i : Band) :=
  checkI zeroI (lo i)

def readyT (p q r : Rect) :=
  andB (positiveI (boxX q r))
    (andB (positiveI (boxY p q))
    (andB (positiveI (boxX p q))
    (andB (positiveI (boxY q r))
    (positiveI (boxTurn p q r)))))

def vFirst (p q r s t : Rect) :=
  productBox (boxTurn p r t) (boxTurn q r s)

def vSecond (p q r s t : Rect) :=
  productBox (boxTurn p q r) (boxTurn r s t)

def dySmall (p q s t : Rect) :=
  productBox (boxY p q) (boxY s t)

def dyLarge (p q s t : Rect) :=
  productBox (boxY p t) (boxY q s)

def fineSmall (p q s t : Rect) :=
  productBox (boxStep p q) (boxStep s t)

def fineLarge (p q s t : Rect) :=
  productBox (boxStep p t) (boxStep q s)

def turnsOK (p q r s t : Rect) :=
  andB (readyT p q s)
    (andB (readyT p q t)
    (andB (readyT p s t)
    (andB (readyT q s t)
    (andB (readyT p r t)
    (andB (readyT q r s)
    (andB (readyT p q r)
    (readyT r s t)))))))

def legsOK (p q s t : Rect) :=
  andB (positiveI (boxY p q))
    (andB (positiveI (boxY s t))
    (andB (positiveI (boxY p t))
    (andB (positiveI (boxY q s))
    (andB (positiveI (boxStep p q))
    (andB (positiveI (boxStep s t))
    (andB (positiveI (boxStep p t))
    (positiveI (boxStep q s))))))))

def weightOK (p q r s t : Rect) :=
  andB (positiveI (vFirst p q r s t))
    (andB (positiveI (vSecond p q r s t))
    (andB (positiveI (dySmall p q s t))
    (andB (positiveI (dyLarge p q s t))
    (andB (positiveI (fineSmall p q s t))
    (positiveI (fineLarge p q s t))))))

def negativeA (p q r s t : Rect) :=
  checkI (hi (productBox (vSecond p q r s t) (dyLarge p q s t)))
    (lo (productBox (vFirst p q r s t) (dySmall p q s t)))

def positiveRay (p q r s t : Rect) :=
  checkI (hi (productBox (vFirst p q r s t) (fineSmall p q s t)))
    (lo (productBox (vSecond p q r s t) (fineLarge p q s t)))

def passes (p q r s t : Rect) :=
  andB (turnsOK p q r s t)
    (andB (legsOK p q s t)
    (andB (weightOK p q r s t)
    (andB (negativeA p q r s t)
    (positiveRay p q r s t))))

def before (b : Band) (k : Zed) :=
  iv (lo b) k

def after (b : Band) (k : Zed) :=
  iv k (hi b)

def leftHalf (p : Rect) (k : Zed) :=
  rect (before (bx p) k) (byy p)

def rightHalf (p : Rect) (k : Zed) :=
  rect (after (bx p) k) (byy p)

def lowHalf (p : Rect) (k : Zed) :=
  rect (bx p) (before (byy p) k)

def highHalf (p : Rect) (k : Zed) :=
  rect (bx p) (after (byy p) k)

theorem minor_law (p q r s t : XY K) :
    minor (diff p q) (diff p r) (diff p s) (diff p t) = lead p q r s t := by
  simp only [minor,triple,xy,diff,x,y,pair,lead,firstW,secondW,turn,dx,dy]
  grind

theorem pencil_law (p q r s t z : XY K) :
    conic p q r s t z = pencil p q r s t z := by
  unfold conic pencil evalQ mix lead along tailQ linX linY
  simp only [turn,dk,diff,dx,dy,pair,x,y]
  grind

theorem incidence_law (p q r s t : XY K) :
    conic p q r s t p = 0 ∧ conic p q r s t q = 0 ∧ conic p q r s t r = 0 ∧
    conic p q r s t s = 0 ∧ conic p q r s t t = 0 := by
  have endA (a b : XY K) : turn a b a = 0 := by unfold turn dx dy;grind
  have endB (a b : XY K) : turn a b b = 0 := by unfold turn dx dy;grind
  have rev (a b c : XY K) : turn a b c = -turn a c b := by unfold turn dx dy;grind
  simp only [pencil_law,pencil,endA,endB,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.zero_mul,Lean.Grind.AddCommMonoid.zero_add]
  rw [rev t s r,rev p t r,rev q s r]
  have perm : turn t r s = turn r s t := by unfold turn dx dy;grind
  rw [perm]; unfold firstW secondW;grind

private theorem pull (a b c d e f u v j k g : K)
    (one : b*e-a*f=g) (two : b*c-a*d=j) (three : d*e-c*f=k) :
    let X := u*k*a-v*j*e
    let Y := u*k*b-v*j*f
    let A := v*(f*(d-b))-u*(b*(f-d))
    let C := v*(e*(c-a))-u*(a*(e-c))
    let B := v*((e-f)*((c-a)-(d-b)))-u*((a-b)*((e-c)-(f-d)))-A-C
    detQ A B C (-Y) X = u*v*g*j*k*(j+k-g)*(u+v) := by
  let X := u*k*a-v*j*e
  let Y := u*k*b-v*j*f
  have h1 : a*Y-b*X = v*j*g := by unfold X Y;rw [← one];grind
  have h2 : e*Y-f*X = u*k*g := by unfold X Y;rw [← one];grind
  have h3 : c*Y-d*X = (u+v)*j*k := by
    have h := congrArg (fun s => u*k*s) two
    have q := congrArg (fun s => v*j*s) three
    unfold X Y;grind
  have split (x y : K) :
      let A := v*(f*(d-b))-u*(b*(f-d))
      let C := v*(e*(c-a))-u*(a*(e-c))
      let B := v*((e-f)*((c-a)-(d-b)))-u*((a-b)*((e-c)-(f-d)))-A-C
      detQ A B C (-y) x = u*(a*y-b*x)*((c*y-d*x)-(e*y-f*x)) + v*(e*y-f*x)*((c*y-d*x)-(a*y-b*x)) := by
    dsimp only;unfold detQ;grind
  dsimp only
  rw [split X Y,h1,h2,h3]
  grind

theorem determinant_law (p q r s t : XY K) :
    fullDet p q r s t = areaProduct p q r s t := by
  have h1 : dy p q*dx p t - dx p q*dy p t = turn p q t := by unfold turn dy dx;grind
  have h2 : dy p q*dx p s - dx p q*dy p s = turn p q s := by unfold turn dy dx;grind
  have h3 : dy p s*dx p t - dx p s*dy p t = turn p s t := by unfold turn dy dx;grind
  have h4 : turn q s t = turn p q s + turn p s t - turn p q t := by unfold turn dy dx;grind
  have xst : dx s t = dx p t - dx p s := by unfold dx;grind
  have yst : dy s t = dy p t - dy p s := by unfold dy;grind
  have xqs : dx q s = dx p s - dx p q := by unfold dx;grind
  have yqs : dy q s = dy p s - dy p q := by unfold dy;grind
  have neg : linX p q r s t = -(firstW p q r s t * turn p s t * dy p q - secondW p q r s t * turn p q s * dy p t) := by
    unfold linX;grind
  unfold fullDet areaProduct
  rw [neg]
  unfold mix lead along tailQ linY dk
  rw [h4,xst,yst,xqs,yqs]
  exact pull _ _ _ _ _ _ (firstW p q r s t) (secondW p q r s t) _ _ _ h1 h2 h3

attribute [local instance] Lean.Grind.Ring.intCast
variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def inBand (i : Band) (a : K) := (lo i : K) ≤ a ∧ a ≤ (hi i : K)
def inside (p : Rect) (a : XY K) :=
  inBand (bx p) (x a) ∧ inBand (byy p) (y a)

theorem subtract_band {i j : Band} {a b : K} (p : inBand i a) (q : inBand j b) :
    inBand (minusBox i j) (a-b) := by
  simp only [inBand,minusBox,iv,lo,hi,subI,Ring.intCast_sub] at p q ⊢
  grind

theorem positive_band {i : Band} {a : K} (p : inBand i a)
    (l : 0 < lo i) : 0 < a := by
  have h : (0:K) < (lo i : K) := OrderedRing.pos_intCast_of_pos _ l
  have m := p.1
  grind

theorem multiply_band {i j : Band} {a b : K} (p : inBand i a) (q : inBand j b)
    (h : 0 < lo i) (g : 0 < lo j) : inBand (productBox i j) (a*b) := by
  have l : (0:K)<(lo i : K) := OrderedRing.pos_intCast_of_pos _ h
  have m : (0:K)<(lo j : K) := OrderedRing.pos_intCast_of_pos _ g
  have u : (0:K)≤a := by have z := p.1;grind
  have v : (0:K)≤b := by have z := q.1;grind
  have n : (0:K)≤(hi i:K) := by have z := p.2;grind
  have e1 := OrderedRing.mul_le_mul_of_nonneg_right p.1 (show (0:K)≤(lo j:K) by grind)
  have e2 := OrderedRing.mul_le_mul_of_nonneg_left q.1 u
  have e3 := OrderedRing.mul_le_mul_of_nonneg_right p.2 v
  have e4 := OrderedRing.mul_le_mul_of_nonneg_left q.2 n
  simp only [inBand,productBox,iv,lo,hi,mulI,Ring.intCast_mul] at *
  grind

theorem separate_band {i j : Band} {a b : K} (p : inBand i a) (q : inBand j b)
    (h : hi i < lo j) : a < b := by
  have g : (0:K) < ((lo j - hi i : Int) : K) := OrderedRing.pos_intCast_of_pos _ (Int.sub_pos_of_lt h)
  rw [Ring.intCast_sub] at g
  have m := p.2;have n := q.1
  grind

theorem x_band {p q : Rect} {a b : XY K} (ha : inside p a) (hb : inside q b) :
    inBand (boxX p q) (dx a b) := subtract_band hb.1 ha.1

theorem y_band {p q : Rect} {a b : XY K} (ha : inside p a) (hb : inside q b) :
    inBand (boxY p q) (dy a b) := subtract_band hb.2 ha.2

theorem k_band {p q : Rect} {a b : XY K} (ha : inside p a) (hb : inside q b) :
    inBand (boxK p q) (dk a b) := subtract_band (x_band ha hb) (y_band ha hb)

theorem turn_band {p q r : Rect} {a b c : XY K} (ha : inside p a) (hb : inside q b) (hc : inside r c)
    (i : 0 < lo (boxX q r)) (j : 0 < lo (boxY p q))
    (k : 0 < lo (boxX p q)) (l : 0 < lo (boxY q r)) :
    inBand (boxTurn p q r) (turn a b c) :=
  subtract_band (multiply_band (x_band hb hc) (y_band ha hb) i j)
    (multiply_band (x_band ha hb) (y_band hb hc) k l)

theorem tilt_band {p q : Rect} {a b : XY K} (ha : inside p a) (hb : inside q b) :
    inBand (boxTilt p q) (tilt a b) := subtract_band (k_band ha hb) (y_band ha hb)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem ray_law (p q r s t : XY K) :
    testRay p q r s t = 4*lead p q r s t + 2*mix p q r s t + tailQ p q r s t := by
  unfold testRay mix lead along tailQ tilt dk
  grind


theorem step_band {p q : Rect} {a b : XY K} (ha : inside p a) (hb : inside q b) :
    inBand (boxStep p q) (rayStep a b) := by
  have eq : rayStep a b = (dy a b - tilt a b) - tilt a b := by unfold rayStep;grind
  rw [eq]
  exact subtract_band (subtract_band (y_band ha hb) (tilt_band ha hb)) (tilt_band ha hb)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem probe_law (p q r s t : XY K) :
    probeQ p q r s t = 25*lead p q r s t + 10*mix p q r s t + 4*tailQ p q r s t := by
  unfold probeQ rayStep mix lead along tailQ tilt dk
  grind

private theorem toPos {i : Band} (h : positiveI i = true) : 0 < lo i :=
  of_decide_eq_true h

theorem triangle_law {p q r : Rect} {a b c : XY K} (ha : inside p a) (hb : inside q b)
    (hc : inside r c) (h : readyT p q r = true) :
    inBand (boxTurn p q r) (turn a b c) ∧ 0 < lo (boxTurn p q r) := by
  simp only [readyT,andB,Bool.and_eq_true] at h
  obtain ⟨i,j,k,l,m⟩ := h
  exact ⟨turn_band ha hb hc (toPos i) (toPos j) (toPos k) (toPos l),toPos m⟩

theorem signs_law {a b c d e : Rect} {p q r s t : XY K}
    (h : passes a b c d e = true) (hp : inside a p) (hq : inside b q)
    (hr : inside c r) (hs : inside d s) (ht : inside e t) :
    lead p q r s t < 0 ∧ 0 < probeQ p q r s t ∧ 0 < areaProduct p q r s t := by
  simp only [passes,turnsOK,legsOK,weightOK,andB,Bool.and_eq_true] at h
  obtain ⟨⟨hpqs,hpqt,hpst,hqst,hprt,hqrs,hpqr,hrst⟩,⟨a1,a2,a3,a4,a5,a6,a7,a8⟩,⟨m1,m2,m3,m4,m5,m6⟩,l,r0⟩ := h
  have pqs := triangle_law hp hq hs hpqs
  have pqt := triangle_law hp hq ht hpqt
  have pst := triangle_law hp hs ht hpst
  have qst := triangle_law hq hs ht hqst
  have prt := triangle_law hp hr ht hprt
  have qrs := triangle_law hq hr hs hqrs
  have pqr := triangle_law hp hq hr hpqr
  have rst := triangle_law hr hs ht hrst
  have u := multiply_band prt.1 qrs.1 prt.2 qrs.2
  have v := multiply_band pqr.1 rst.1 pqr.2 rst.2
  have dyA := multiply_band (y_band hp hq) (y_band hs ht) (toPos a1) (toPos a2)
  have dyB := multiply_band (y_band hp ht) (y_band hq hs) (toPos a3) (toPos a4)
  have dkA := multiply_band (step_band hp hq) (step_band hs ht) (toPos a5) (toPos a6)
  have dkB := multiply_band (step_band hp ht) (step_band hq hs) (toPos a7) (toPos a8)
  have dx0 := separate_band (multiply_band v dyB (toPos m2) (toPos m4))
    (multiply_band u dyA (toPos m1) (toPos m3)) (of_decide_eq_true l)
  have dx1 := separate_band (multiply_band u dkA (toPos m1) (toPos m5))
    (multiply_band v dkB (toPos m2) (toPos m6)) (of_decide_eq_true r0)
  have hu : 0 < firstW p q r s t := positive_band u (toPos m1)
  have hv : 0 < secondW p q r s t := positive_band v (toPos m2)
  have sum : 0 < firstW p q r s t + secondW p q r s t := by grind
  refine ⟨?_,?_,?_⟩
  · unfold lead firstW secondW; grind
  · unfold probeQ firstW secondW; grind
  · exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos
      (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hu hv)
        (positive_band pqt.1 pqt.2)) (positive_band pqs.1 pqs.2))
        (positive_band pst.1 pst.2)) (positive_band qst.1 qst.2)) sum

private theorem opposite (a b c : K) (u : a<0) (v : 0<25*a+10*b+4*c) :
    0 < deltaQ a b c := by
  have m := OrderedRing.mul_pos (show 0 < -a by grind) v
  have q := OrderedRing.sq_nonneg (a:=b+5*a)
  unfold deltaQ
  grind

def Certified (p q r s t : XY K) :=
  (conic p q r s t p = 0 ∧ conic p q r s t q = 0 ∧ conic p q r s t r = 0 ∧
   conic p q r s t s = 0 ∧ conic p q r s t t = 0) ∧
  minor (diff p q) (diff p r) (diff p s) (diff p t) < 0 ∧
  0 < deltaQ (lead p q r s t) (mix p q r s t) (tailQ p q r s t) ∧
  0 < fullDet p q r s t


theorem leaf_law {a b c d e : Rect} {p q r s t : XY K}
    (h : passes a b c d e = true) (hp : inside a p) (hq : inside b q)
    (hr : inside c r) (hs : inside d s) (ht : inside e t) :
    Certified p q r s t := by
  obtain ⟨fa,fb,g⟩ := signs_law h hp hq hr hs ht
  refine ⟨incidence_law _ _ _ _ _,?_,opposite _ _ _ fa ?_,?_⟩
  · rw [minor_law];exact fa
  · rw [← probe_law];exact fb
  · rw [determinant_law];exact g

-- A rational report has center f/g and radius 1/(2g) in twelve-place units.
def InsideScaled (g f : Zed) (u : K) :=
    ((2*f-1:Int):K) ≤ ((2*g:Int):K)*u ∧ ((2*g:Int):K)*u ≤ ((2*f+1:Int):K)

theorem scale_band (g f c : Zed) (u : K) (pos : 0<g)
    (l : 2*g*(c-1) ≤ 2*f-1) (r : 2*f+1 ≤ 2*g*(c+1)) (h : InsideScaled g f u) :
    inBand (unitBox c) u := by
  have a := OrderedRing.nonneg_intCast_of_nonneg (R:=K) _ (Int.sub_nonneg_of_le l)
  have b := OrderedRing.nonneg_intCast_of_nonneg (R:=K) _ (Int.sub_nonneg_of_le r)
  have p : (0:K)<((2*g:Int):K) := OrderedRing.pos_intCast_of_pos _ (Int.mul_pos (by decide : (0:Int)<2) pos)
  rw [Ring.intCast_sub, Ring.intCast_mul (2*g)] at a b
  unfold InsideScaled at h
  change ((c-1:Int):K) ≤ u ∧ u ≤ ((c+1:Int):K)
  constructor
  · by_cases s : u < ((c-1:Int):K)
    · have k := OrderedRing.mul_lt_mul_of_pos_left s p
      grind
    · grind
  · by_cases s : ((c+1:Int):K) < u
    · have k := OrderedRing.mul_lt_mul_of_pos_left s p
      grind
    · grind

-- Eliminate four coefficients without division. The constant term is zero
-- because coordinates are measured from the first data point.
def yy (p : XY K) := y p*y p
def cof (f g h : XY K → K) (p q r : XY K) :=
  f p*(g q*h r - g r*h q) - f q*(g p*h r-g r*h p) + f r*(g p*h q-g q*h p)

def laplace (p q r s : XY K) (f g h k : XY K → K) :=
  f p*cof g h k q r s - f q*cof g h k p r s +
  f r*cof g h k p q s - f s*cof g h k p q r

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
private theorem vanish (p q r s : XY K) (f : XY K → K)
    (h : f p=0 ∧ f q=0 ∧ f r=0 ∧ f s=0) (u v w : XY K → K) :
    laplace p q r s f u v w=0 := by
  unfold laplace
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  grind

theorem kernel_law (p q r s : XY K) (b c d e : K)
    (neg : minor p q r s < 0)
    (h : evalQ 0 b c d e p=0 ∧ evalQ 0 b c d e q=0 ∧
         evalQ 0 b c d e r=0 ∧ evalQ 0 b c d e s=0) :
    b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  have kill (a : K) (eq : a * minor p q r s=0) : a=0 := by
    by_cases g : a<0
    · have z := OrderedRing.mul_pos_of_neg_of_neg g neg
      grind
    by_cases u : 0<a
    · have z := OrderedRing.mul_neg_of_pos_of_neg u neg
      grind
    grind
  have v := vanish p q r s (evalQ 0 b c d e) h
  refine ⟨kill b ?_,kill c ?_,kill d ?_,kill e ?_⟩
  · rw [←v yy x y]
    unfold laplace cof minor evalQ triple xy yy;grind
  · rw [←v x xy y]
    unfold laplace cof minor evalQ triple xy;grind
  · rw [←v xy yy y]
    unfold laplace cof minor evalQ triple xy yy;grind
  · rw [←v xy x yy]
    unfold laplace cof minor evalQ triple xy yy;grind

theorem uniqueness_law (p q r s t : XY K) (a b c d e : K)
    (cert : Certified p q r s t)
    (h : evalQ a b c d e (diff p q)=0 ∧ evalQ a b c d e (diff p r)=0 ∧
         evalQ a b c d e (diff p s)=0 ∧ evalQ a b c d e (diff p t)=0) :
    lead p q r s t*b = a*mix p q r s t ∧ lead p q r s t*c = a*tailQ p q r s t ∧
    lead p q r s t*d = a*linX p q r s t ∧ lead p q r s t*e = a*linY p q r s t := by
  let A := lead p q r s t
  let B := mix p q r s t
  let C := tailQ p q r s t
  let D := linX p q r s t
  let E := linY p q r s t
  have sub (z : XY K) (v : evalQ a b c d e z=0) (w : evalQ A B C D E z=0) :
      evalQ 0 (A*b-a*B) (A*c-a*C) (A*d-a*D) (A*e-a*E) z=0 := by
    have ident : evalQ 0 (A*b-a*B) (A*c-a*C) (A*d-a*D) (A*e-a*E) z =
        A*evalQ a b c d e z - a*evalQ A B C D E z := by unfold evalQ;grind
    rw [ident,v,w];grind
  obtain ⟨⟨_,w1,w2,w3,w4⟩,m,_⟩ := cert
  obtain ⟨u1,u2,u3,u4⟩ := h
  have eq := kernel_law _ _ _ _ _ _ _ _ m ⟨sub _ u1 w1, sub _ u2 w2,sub _ u3 w3,sub _ u4 w4⟩
  change A*b = a*B ∧ A*c = a*C ∧ A*d = a*D ∧ A*e = a*E
  grind

-- Each cut covers a full real rectangle by two closed pieces. The leaves
-- can be checked with integers alone. Cuts are needed on the outer pair.
inductive Split where
  | leaf
  | px (k : Zed) (l r : Split)
  | py (k : Zed) (l r : Split)
  | tx (k : Zed) (l r : Split)
  | ty (k : Zed) (l r : Split)

def checkSplit : Split → Rect → Rect → Rect → Rect → Rect → Bool
  | .leaf, a,b,c,d,e => passes a b c d e
  | .px k l r, a,b,c,d,e =>
    andB (checkSplit l (leftHalf a k) b c d e)
         (checkSplit r (rightHalf a k) b c d e)
  | .py k l r, a,b,c,d,e =>
    andB (checkSplit l (lowHalf a k) b c d e)
         (checkSplit r (highHalf a k) b c d e)
  | .tx k l r, a,b,c,d,e =>
    andB (checkSplit l a b c d (leftHalf e k))
         (checkSplit r a b c d (rightHalf e k))
  | .ty k l r, a,b,c,d,e =>
    andB (checkSplit l a b c d (lowHalf e k))
         (checkSplit r a b c d (highHalf e k))

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem cut_x_law {a : Rect} {p : XY K} (k : Zed) (h : inside a p) :
    inside (leftHalf a k) p ∨ inside (rightHalf a k) p := by
  by_cases z : x p ≤ (k:K)
  · exact Or.inl ⟨⟨h.1.1,z⟩,h.2⟩
  · exact Or.inr ⟨⟨by change (k:K) ≤ x p;grind,h.1.2⟩,h.2⟩

omit [LT K] [LawfulOrderLT K] [OrderedRing K] in
theorem cut_y_law {a : Rect} {p : XY K} (k : Zed) (h : inside a p) :
    inside (lowHalf a k) p ∨ inside (highHalf a k) p := by
  by_cases z : y p ≤ (k:K)
  · exact Or.inl ⟨h.1,h.2.1,z⟩
  · exact Or.inr ⟨h.1,by change (k:K) ≤ y p;grind,h.2.2⟩

theorem cover_law {a b c d e : Rect} {p q r s t : XY K}
    (tree : Split) (ok : checkSplit tree a b c d e = true)
    (hp : inside a p) (hq : inside b q) (hr : inside c r) (hs : inside d s) (ht : inside e t) :
    Certified p q r s t := by
  induction tree generalizing a e with
  | leaf => exact leaf_law ok hp hq hr hs ht
  | px k _ _ u v =>
    simp only [checkSplit,andB,Bool.and_eq_true] at ok
    rcases cut_x_law k hp with lo|hi
    · exact u ok.1 lo ht
    · exact v ok.2 hi ht
  | py k _ _ u v =>
    simp only [checkSplit,andB,Bool.and_eq_true] at ok
    rcases cut_y_law k hp with lo|hi
    · exact u ok.1 lo ht
    · exact v ok.2 hi ht
  | tx k _ _ u v =>
    simp only [checkSplit,andB,Bool.and_eq_true] at ok
    rcases cut_x_law k ht with lo|hi
    · exact u ok.1 hp lo
    · exact v ok.2 hp hi
  | ty k _ _ u v =>
    simp only [checkSplit,andB,Bool.and_eq_true] at ok
    rcases cut_y_law k ht with lo|hi
    · exact u ok.1 hp lo
    · exact v ok.2 hp hi

end TenGuard
