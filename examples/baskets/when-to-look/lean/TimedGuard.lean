namespace TimedGuard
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

def centerp : XY Zed := (844038366464105,-86620650942425)
def readp : XY Zed := (84403836646411,-8662065094242)
def centerq : XY Zed := (844176329710716,-86564166697605)
def readq : XY Zed := (84417632971072,-8656416669761)
def centerr : XY Zed := (844528597944774,-86420010813605)
def readr : XY Zed := (84452859794477,-8642001081360)
def centers : XY Zed := (844952999857086,-86246465970735)
def reads : XY Zed := (84495299985709,-8624646597074)
def centert : XY Zed := (845143222387436,-86168726820737)
def readt : XY Zed := (84514322238744,-8616872682074)
def twice (v : XY Zed) : XY Zed := (v.1+v.1,v.2+v.2)
def mark (fine : Bool) (j k : XY Zed) := if fine then k else twice j
def zx (p : XY Zed) := p.1
def zy (p : XY Zed) := p.2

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

def boxX (p q : XY Zed) :=
  minusBox (unitBox (zx q)) (unitBox (zx p))

def boxY (p q : XY Zed) :=
  minusBox (unitBox (zy q)) (unitBox (zy p))

def boxK (p q : XY Zed) :=
  minusBox (boxX p q) (boxY p q)

def boxTurn (p q r : XY Zed) :=
  minusBox (productBox (boxX q r) (boxY p q)) (productBox (boxX p q) (boxY q r))

def tilt (p q : XY K) :=
  dk p q - dy p q

def testRay (p q r s t : XY K) :=
  secondW p q r s t * (tilt p t * tilt q s) - firstW p q r s t * (tilt p q * tilt s t)

def boxTilt (p q : XY Zed) :=
  minusBox (boxK p q) (boxY p q)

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
def inside (p : XY Zed) (a : XY K) :=
  inBand (unitBox (zx p)) (x a) ∧ inBand (unitBox (zy p)) (y a)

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

theorem x_band {p q : XY Zed} {a b : XY K} (ha : inside p a) (hb : inside q b) :
    inBand (boxX p q) (dx a b) := subtract_band hb.1 ha.1

theorem y_band {p q : XY Zed} {a b : XY K} (ha : inside p a) (hb : inside q b) :
    inBand (boxY p q) (dy a b) := subtract_band hb.2 ha.2

theorem k_band {p q : XY Zed} {a b : XY K} (ha : inside p a) (hb : inside q b) :
    inBand (boxK p q) (dk a b) := subtract_band (x_band ha hb) (y_band ha hb)

theorem turn_band {p q r : XY Zed} {a b c : XY K} (ha : inside p a) (hb : inside q b) (hc : inside r c)
    (i : 0 < lo (boxX q r)) (j : 0 < lo (boxY p q))
    (k : 0 < lo (boxX p q)) (l : 0 < lo (boxY q r)) :
    inBand (boxTurn p q r) (turn a b c) :=
  subtract_band (multiply_band (x_band hb hc) (y_band ha hb) i j)
    (multiply_band (x_band ha hb) (y_band hb hc) k l)

theorem tilt_band {p q : XY Zed} {a b : XY K} (ha : inside p a) (hb : inside q b) :
    inBand (boxTilt p q) (tilt a b) := subtract_band (k_band ha hb) (y_band ha hb)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem ray_law (p q r s t : XY K) :
    testRay p q r s t = 4*lead p q r s t + 2*mix p q r s t + tailQ p q r s t := by
  unfold testRay mix lead along tailQ tilt dk
  grind

def inEnvelope (fine : Bool) (p q r s t : XY K) :=
  inside (mark fine readp centerp) p ∧ inside (mark fine readq centerq) q ∧ inside (mark fine readr centerr) r ∧ inside (mark fine reads centers) s ∧ inside (mark fine readt centert) t

theorem signs_law (fine : Bool) (p q r s t : XY K) (h : inEnvelope fine p q r s t) :
    lead p q r s t < 0 ∧ 0 < testRay p q r s t ∧ 0 < areaProduct p q r s t := by
  obtain ⟨hp,hq,hr,hs,ht⟩ := h
  have pqs := turn_band hp hq hs (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide)
  have pqt := turn_band hp hq ht (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide)
  have pst := turn_band hp hs ht (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide)
  have qst := turn_band hq hs ht (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide)
  have prt := turn_band hp hr ht (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide)
  have qrs := turn_band hq hr hs (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide)
  have pqr := turn_band hp hq hr (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide)
  have rst := turn_band hr hs ht (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide) (by cases fine <;> decide)
  have u := multiply_band prt qrs (by cases fine <;> decide) (by cases fine <;> decide)
  have v := multiply_band pqr rst (by cases fine <;> decide) (by cases fine <;> decide)
  have dyA := multiply_band (y_band hp hq) (y_band hs ht) (by cases fine <;> decide) (by cases fine <;> decide)
  have dyB := multiply_band (y_band hp ht) (y_band hq hs) (by cases fine <;> decide) (by cases fine <;> decide)
  have dkA := multiply_band (tilt_band hp hq) (tilt_band hs ht) (by cases fine <;> decide) (by cases fine <;> decide)
  have dkB := multiply_band (tilt_band hp ht) (tilt_band hq hs) (by cases fine <;> decide) (by cases fine <;> decide)
  have dx0 := separate_band (multiply_band v dyB (by cases fine <;> decide) (by cases fine <;> decide))
    (multiply_band u dyA (by cases fine <;> decide) (by cases fine <;> decide)) (by cases fine <;> decide)
  have dx1 := separate_band (multiply_band u dkA (by cases fine <;> decide) (by cases fine <;> decide))
    (multiply_band v dkB (by cases fine <;> decide) (by cases fine <;> decide)) (by cases fine <;> decide)
  have hu : 0 < firstW p q r s t := positive_band u (by cases fine <;> decide)
  have hv : 0 < secondW p q r s t := positive_band v (by cases fine <;> decide)
  have sum : 0 < firstW p q r s t + secondW p q r s t := by grind
  refine ⟨?_,?_,?_⟩
  · unfold lead firstW secondW; grind
  · unfold testRay firstW secondW; grind
  · exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos
      (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hu hv)
        (positive_band pqt (by cases fine <;> decide))) (positive_band pqs (by cases fine <;> decide)))
        (positive_band pst (by cases fine <;> decide))) (positive_band qst (by cases fine <;> decide))) sum

private theorem opposite (a b c : K) (u : a<0) (v : 0<4*a+2*b+c) :
    0 < deltaQ a b c := by
  have m := OrderedRing.mul_pos (show 0 < -(a+a) by grind) v
  have q := OrderedRing.sq_nonneg (a:=b+4*a)
  unfold deltaQ
  grind

def Certified (p q r s t : XY K) :=
  (conic p q r s t p = 0 ∧ conic p q r s t q = 0 ∧ conic p q r s t r = 0 ∧
   conic p q r s t s = 0 ∧ conic p q r s t t = 0) ∧
  minor (diff p q) (diff p r) (diff p s) (diff p t) < 0 ∧
  0 < deltaQ (lead p q r s t) (mix p q r s t) (tailQ p q r s t) ∧
  0 < fullDet p q r s t

theorem guard_law (fine : Bool) (p q r s t : XY K) (h : inEnvelope fine p q r s t) :
    Certified p q r s t := by
  obtain ⟨a,b,g⟩ := signs_law fine _ _ _ _ _ h
  refine ⟨incidence_law _ _ _ _ _,?_,opposite _ _ _ a ?_,?_⟩
  · rw [minor_law]; exact a
  · rw [← ray_law];exact b
  · rw [determinant_law]; exact g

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

end TimedGuard
