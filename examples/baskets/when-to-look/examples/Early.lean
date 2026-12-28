namespace Early
abbrev ZPair := Int × Int
def first (p : ZPair) := p.1
def second (p : ZPair) := p.2
def absZ (x : Int) : Int := x.natAbs
def less (x y : Int) := decide (x<y)
def eq0 (x : Int) := decide (x=0)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def SlopeAt (n i : Int) (p : ZPair) :=
  let d : Int := 139600000000000000
  let e := d-497*i
  let x := 641*d-e
  let y := 148*d+e
  let z := 396*d-e
  let w := 438*d+e
  let l := 308*x-379*y
  let r := 874*w+1078*z
  let N := x*w+y*z
  (less (absZ (n*(z*l+x*r)-2*N*first p)) N) && (less (absZ (n*(w*l-y*r)-2*N*second p)) N)

def tri (a b c : ZPair) :=
  let x := first a
  let y := second a
  let r := first b
  let s := second b
  let u := first c
  let v := second c
  y*y*(r*v-u*s)-x*(s*s*v-v*v*s)+y*(s*s*u-v*v*r)

def shift (p q : ZPair) :=
  (first q-first p,second q-second p)

def xy (p : ZPair) :=
  first p*second p

def minor (p q r s t : ZPair) :=
  let a := shift p q
  let b := shift p r
  let c := shift p s
  let d := shift p t
  xy a * tri b c d - xy b * tri a c d + xy c * tri a b d - xy d * tri a b c

def onCurve (a b c d e f : Int) (p : ZPair) :=
  let x := first p
  let y := second p
  eq0 (a*x*x+b*x*y+c*y*y+d*x+e*y+f)

def Inside (a b : ZPair) :=
  (less (absZ (first b-20*first a)) 10) && (less (absZ (second b-20*second a)) 10)

def certificate (u v w m z p q r s t : ZPair) (a b c d e f : Int) (hyp : Bool) :=
  let delta := b*b-4*a*c
  let det := 4*a*c*f+b*d*e-a*e*e-c*d*d-b*b*f
  SlopeAt 100000000000 0 u && SlopeAt 100000000000 12500000000000 v &&
  SlopeAt 100000000000 44399999999999 w && SlopeAt 100000000000 82800000000000 m &&
  SlopeAt 100000000000 100000000000000 z &&
  Inside u p && Inside v q && Inside w r && Inside m s && Inside z t &&
  onCurve a b c d e f p && onCurve a b c d e f q && onCurve a b c d e f r &&
  onCurve a b c d e f s && onCurve a b c d e f t &&
  (less 0 (absZ (minor p q r s t))) && (less 0 (absZ det)) &&
  (if hyp then (less 0 delta) else (less delta 0))

def Certified (u v w m z p q r s t : ZPair) (a b c d e f : Int) (hyp : Bool) :=
  certificate u v w m z p q r s t a b c d e f hyp = true

theorem open_fit : Certified (84403836646411,(-8662065094242)) (84417632971072,(-8656416669761)) (84452859794477,(-8642001081361)) (84495299985709,(-8624646597074)) (84514322238744,(-8616872682074)) (1688076732928220,(-173241301884840)) (1688352659421440,(-173128333395220)) (1689057195889540,(-172840021627220)) (1689905999714180,(-172492931941480)) (1690286444774880,(-172337453641480)) 26944052316154298134385729163599318238599360608 (-141876532838150260717279373432882174308032575336) 63353458884744807765553527446587916889322150503 (-72943924537698830314885649098757880443841628806767174408385760) 157406926973475219154255086721096054464157714797094782592827460 30232042737580099920264855000949940294019595965986389531981008958039159496800 true := by
  rfl

theorem closed_fit : Certified (84403836646411,(-8662065094242)) (84417632971072,(-8656416669761)) (84452859794477,(-8642001081361)) (84495299985709,(-8624646597074)) (84514322238744,(-8616872682074)) (1688076732928228,(-173241301884848)) (1688352659421432,(-173128333395212)) (1689057195889548,(-172840021627228)) (1689905999714172,(-172492931941472)) (1690286444774888,(-172337453641488)) 9541526842314419520715748657780786239129596314 18629706974313593976502175460482067578945081000 686473186741201887973907048605274856962204401719 (-303484922091146307881433453554404414817540389580662632003426520) 876778917034684384403972565186276982840425789620790194705073060 621855940251131326960810459415659165796500991641930388672477375372665877570688 false := by
  rfl

end Early
