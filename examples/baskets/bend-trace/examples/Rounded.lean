namespace Rounded
abbrev ZPair := Int × Int
def first (p : ZPair) := p.1
def second (p : ZPair) := p.2
def absZ (x : Int) : Int := x.natAbs
def less (x y : Int) := decide (x<y)
def eq0 (x : Int) := decide (x=0)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def SlopeAt (n i : Int) (p : ZPair) :=
  let d : Int := 5584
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

def certificate (n : Int) (p q r s t : ZPair) (a b c d e f : Int) (hyp : Bool) :=
  let delta := b*b-4*a*c
  let det := 4*a*c*f+b*d*e-a*e*e-c*d*d-b*b*f
  SlopeAt n 0 p && SlopeAt n 1 q && SlopeAt n 2 r && SlopeAt n 3 s && SlopeAt n 4 t &&
  onCurve a b c d e f p && onCurve a b c d e f q && onCurve a b c d e f r &&
  onCurve a b c d e f s && onCurve a b c d e f t &&
  (less 0 (absZ (minor p q r s t))) && (less 0 (absZ det)) &&
  (if hyp then (less 0 delta) else (less delta 0))

def Certified (n : Int) (p q r s t : ZPair) (a b c d e f : Int) (hyp : Bool) :=
  certificate n p q r s t a b c d e f hyp = true

theorem round4 : Certified 10000 (8440384,(-866207)) (8443143,(-865077)) (8445905,(-863947)) (8448668,(-862817)) (8451432,(-861687)) 638450 (-3122190) 3817087 (-13481989801380) 32965259025948 71173957930789838373 false := by
  rfl

theorem round6 : Certified 1000000 (844038366,(-86620651)) (844314334,(-86507681)) (844590466,(-86394703)) (844866762,(-86281719)) (845143222,(-86168727)) 110180935170229 (-538736047719627) 658536772803444 (-232658033366088210369757) 568795981453621803003258 122820096993408258568753464974670 true := by
  rfl

theorem round8 : Certified 100000000 (84403836646,(-8662065094)) (84431433399,(-8650768067)) (84459046573,(-8639470325)) (84486676182,(-8628171864)) (84514322239,(-8616872682)) 277780773049384389826795486377148 (-1357599309013260787721598967407969) 1664082569502941134439502648822513 (-58743892852552739866157840765394601430962270) 143641893947930494050720083107884722344647060 3106118120320653581262157698473927893695750236443298868 false := by
  rfl

theorem round9 : Certified 1000000000 (844038366464,(-86620650942)) (844314333993,(-86507680670)) (844590465733,(-86394703248)) (844866761820,(-86281718643)) (845143222387,(-86168726821)) 404350803154491167955014401253525495397 (-1981685751183168501043962137034522126934) 2374670579923657538418210499810593242752 (-844953403994680203858082250738878910360169750533313) 2061354448268165147165813843139342419059695915272828 440968325162377155296615941818222833559691232606170868516608776 true := by
  rfl

end Rounded
