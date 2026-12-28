import BandCases
import Reports
namespace DialSets
open Guard Reports
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000
abbrev Stamp := Zed × XY Zed × XY Zed × XY Zed
def mark (i a b c d e f : Zed) : Stamp := (i,(a,b),(c,d),(e,f))
def moment (s : Stamp) := s.1
def coarse (s : Stamp) := s.2.1
def fine (s : Stamp) := s.2.2.1
def center (s : Stamp) := s.2.2.2
def passesI := BandCases.passes
def eqB (x y : Zed) := x==y
def andB (x y : Bool) := x && y
def ltB (x y : Zed) := decide (x < y)

def s70 : Stamp :=
  mark 45882792291 8440434298 (-866185776) 844043429849999 (-86618577650000) 844043429850000 (-86618577650000)

def s71 : Stamp :=
  mark 1498291260676 8442037387 (-865529469) 844203738650001 (-86552946850001) 844203738650000 (-86552946850000)

def s72 : Stamp :=
  mark 5033357318844 8445941512 (-863931957) 844594151250000 (-86393195750000) 844594151250000 (-86393195750000)

def s73 : Stamp :=
  mark 8489302964155 8449761435 (-862370063) 844976143450000 (-86237006250000) 844976143450000 (-86237006250000)

def s74 : Stamp :=
  mark 9941682797583 8451367715 (-861713626) 845136771549999 (-86171362650000) 845136771550000 (-86171362650000)

def s80 : Stamp :=
  mark 125422460 84403838030 (-8662064527) 844038380304999 (-86620645275000) 844038380305000 (-86620645275000)

def s81 : Stamp :=
  mark 1464281294940 84419998419 (-8655448371) 844199984185001 (-86554483705000) 844199984185000 (-86554483705000)

def s82 : Stamp :=
  mark 4999687846600 84459043124 (-8639471735) 844590431245000 (-86394717355000) 844590431245000 (-86394717355000)

def s83 : Stamp :=
  mark 8535492318420 84498125098 (-8623491866) 844981250975007 (-86234918655003) 844981250975010 (-86234918655000)

def s84 : Stamp :=
  mark 9999700114850 84514318921 (-8616874037) 845143189214999 (-86168740375000) 845143189215000 (-86168740375000)

def s90 : Stamp :=
  mark 927840 844038366566 (-86620650900) 844038366566496 (-86620650900499) 844038366566500 (-86620650900500)

def s91 : Stamp :=
  mark 1464472218010 844200005262 (-86554475078) 844200005261502 (-86554475077501) 844200005261500 (-86554475077500)

def s92 : Stamp :=
  mark 4999997710630 844590465480 (-86394703351) 844590465480498 (-86394703351500) 844590465480500 (-86394703351500)

def s93 : Stamp :=
  mark 8535531182120 844981255273 (-86234916899) 844981255272500 (-86234916898500) 844981255272500 (-86234916898500)

def s94 : Stamp :=
  mark 9999999385800 845143222319 (-86168726848) 845143222319495 (-86168726848498) 845143222319490 (-86168726848500)

def arcRetained (i : Zed) :=
  13960000000000000 - 497*i

def arcARun (i : Zed) :=
  641*13960000000000000 - arcRetained i

def arcARise (i : Zed) :=
  148*13960000000000000 + arcRetained i

def arcBRun (i : Zed) :=
  396*13960000000000000 - arcRetained i

def arcBRise (i : Zed) :=
  438*13960000000000000 + arcRetained i

def arcLevelA (i : Zed) :=
  308*arcARun i - 379*arcARise i

def arcLevelB (i : Zed) :=
  874*arcBRise i + 1078*arcBRun i

def arcRawX (i : Zed) :=
  arcBRun i * arcLevelA i + arcARun i * arcLevelB i

def arcRawY (i : Zed) :=
  arcBRise i * arcLevelA i - arcARise i * arcLevelB i

def arcDen (i : Zed) :=
  2 * (arcARun i * arcBRise i + arcARise i * arcBRun i)

def step : Zed :=
  10000000000000

def dbl (s : Stamp) :=
  intPair (2*zx (coarse s)) (2*zy (coarse s))

def offsetBy (s : Stamp) (u : Zed) :=
  intPair (zx (center s)+u) (zy (center s)-u)

def checkPoint (d : Zed) (s : Stamp) (p : XY Zed) :=
  bothI (strictRound (d*arcRawX (moment s)) (arcDen (moment s)) (zx p))
    (strictRound (d*arcRawY (moment s)) (arcDen (moment s)) (zy p))

def sound (d : Zed) (s : Stamp) :=
  bothI (checkPoint d s (coarse s)) (checkPoint trillion s (fine s))

def order (p q r s t : Stamp) :=
  bothI (strictI 0 (moment p)) (bothI (strictI (moment p) (moment q))
    (bothI (strictI (moment q) (moment r)) (bothI (strictI (moment r) (moment s))
    (bothI (strictI (moment s) (moment t)) (strictI (moment t) step)))))

def table (d : Zed) (p q r s t : Stamp) :=
  bothI (order p q r s t) (bothI (sound d p) (bothI (sound d q)
    (bothI (sound d r) (bothI (sound d s) (sound d t)))))

def covers (p q r s t : Stamp) :=
  bothI (passesI (dbl p) (dbl q) (dbl r) (dbl s) (dbl t))
    (passesI (fine p) (fine q) (fine r) (fine s) (fine t))

def opposing (p q r s t : Stamp) :=
  bothI (validFit (center p) (center q) (center r) (center s) (center t))
   (bothI (strictI 0 (cut (center p) (center q) (center r) (center s) (center t)))
   (bothI (validFit (offsetBy p 3) (offsetBy q (-3)) (offsetBy r 3) (offsetBy s (-3)) (offsetBy t 3))
   (strictI (cut (offsetBy p 3) (offsetBy q (-3)) (offsetBy r 3) (offsetBy s (-3)) (offsetBy t 3)) 0)))

def strictB (a b k : Zed) :=
  ltB (2 * absI (a-k*b)) b

def shareB (g u d x y : Zed) :=
  andB (strictB (g*u) d (nearest (g*u) d))
   (andB (strictB (g*x) trillion (nearest (g*u) d)) (strictB (g*y) trillion (nearest (g*u) d)))

def pairB (g : Zed) (p : Stamp) (k : Zed) :=
  andB (shareB g (arcRawX (moment p)) (arcDen (moment p)) (zx (center p)) (zx (offsetBy p k)))
    (shareB g (arcRawY (moment p)) (arcDen (moment p)) (zy (center p)) (zy (offsetBy p k)))

def coexist (g : Zed) (p q r s t : Stamp) :=
  andB (pairB g p 3) (andB (pairB g q (-3)) (andB (pairB g r 3)
    (andB (pairB g s (-3)) (pairB g t 3))))

def sevenB : Bool :=
  andB (coexist (tenPow 0) s70 s71 s72 s73 s74)
   (andB (coexist (tenPow 1) s70 s71 s72 s73 s74)
   (andB (coexist (tenPow 2) s70 s71 s72 s73 s74)
   (andB (coexist (tenPow 3) s70 s71 s72 s73 s74)
   (andB (coexist (tenPow 4) s70 s71 s72 s73 s74)
   (andB (coexist (tenPow 5) s70 s71 s72 s73 s74)
   (andB (coexist (tenPow 6) s70 s71 s72 s73 s74)
   (andB (coexist (tenPow 8) s70 s71 s72 s73 s74)
   (andB (coexist (tenPow 9) s70 s71 s72 s73 s74)
   (andB (coexist (tenPow 10) s70 s71 s72 s73 s74)
   (coexist (tenPow 11) s70 s71 s72 s73 s74))))))))))

def eightB : Bool :=
  andB (coexist (tenPow 0) s80 s81 s82 s83 s84)
   (andB (coexist (tenPow 1) s80 s81 s82 s83 s84)
   (andB (coexist (tenPow 2) s80 s81 s82 s83 s84)
   (andB (coexist (tenPow 3) s80 s81 s82 s83 s84)
   (andB (coexist (tenPow 4) s80 s81 s82 s83 s84)
   (andB (coexist (tenPow 5) s80 s81 s82 s83 s84)
   (andB (coexist (tenPow 6) s80 s81 s82 s83 s84)
   (andB (coexist (tenPow 7) s80 s81 s82 s83 s84)
   (andB (coexist (tenPow 9) s80 s81 s82 s83 s84)
   (andB (coexist (tenPow 10) s80 s81 s82 s83 s84)
   (coexist (tenPow 11) s80 s81 s82 s83 s84))))))))))

def nineB : Bool :=
  andB (coexist (tenPow 0) s90 s91 s92 s93 s94)
   (andB (coexist (tenPow 1) s90 s91 s92 s93 s94)
   (andB (coexist (tenPow 2) s90 s91 s92 s93 s94)
   (andB (coexist (tenPow 3) s90 s91 s92 s93 s94)
   (andB (coexist (tenPow 4) s90 s91 s92 s93 s94)
   (andB (coexist (tenPow 5) s90 s91 s92 s93 s94)
   (andB (coexist (tenPow 6) s90 s91 s92 s93 s94)
   (andB (coexist (tenPow 7) s90 s91 s92 s93 s94)
   (andB (coexist (tenPow 8) s90 s91 s92 s93 s94)
   (andB (coexist (tenPow 10) s90 s91 s92 s93 s94)
   (coexist (tenPow 11) s90 s91 s92 s93 s94))))))))))

theorem seven_table : table (tenPow 7) s70 s71 s72 s73 s74 := by
  unfold table order sound checkPoint strictRound bothI strictI
  decide

theorem seven_corner : covers s70 s71 s72 s73 s74 := by
  unfold covers passesI bothI BandCases.passes BandCases.convex BandCases.positiveT BandCases.steps BandCases.increases BandCases.bothI BandCases.sideI
  decide

theorem seven_rivals : opposing s70 s71 s72 s73 s74 := by
  unfold opposing validFit bothI strictI eqI
  decide

theorem seven_shared : sevenB = true := by rfl

theorem eight_table : table (tenPow 8) s80 s81 s82 s83 s84 := by
  unfold table order sound checkPoint strictRound bothI strictI
  decide

theorem eight_corner : covers s80 s81 s82 s83 s84 := by
  unfold covers passesI bothI BandCases.passes BandCases.convex BandCases.positiveT BandCases.steps BandCases.increases BandCases.bothI BandCases.sideI
  decide

theorem eight_rivals : opposing s80 s81 s82 s83 s84 := by
  unfold opposing validFit bothI strictI eqI
  decide

theorem eight_shared : eightB = true := by rfl

theorem nine_table : table (tenPow 9) s90 s91 s92 s93 s94 := by
  unfold table order sound checkPoint strictRound bothI strictI
  decide

theorem nine_corner : covers s90 s91 s92 s93 s94 := by
  unfold covers passesI bothI BandCases.passes BandCases.convex BandCases.positiveT BandCases.steps BandCases.increases BandCases.bothI BandCases.sideI
  decide

theorem nine_rivals : opposing s90 s91 s92 s93 s94 := by
  unfold opposing validFit bothI strictI eqI
  decide

theorem nine_shared : nineB = true := by rfl
end DialSets
