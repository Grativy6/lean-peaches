import BorrowedDigit
namespace ClockData
open TenGuard TenReports
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

abbrev Poly := Zed × Zed × Zed
def poly (a b c : Zed) : Poly := (a,b,c)
def pc (p : Poly) := p.1
def pl (p : Poly) := p.2.1
def ps (p : Poly) := p.2.2

def unitTime : Zed :=
  1000000000000000

def nominal (i : Zed) :=
  100000000000*i

def windowSize : Zed :=
  19

def coordX : Poly :=
  poly 1117906717836720 938082390840 220085019

def coordY : Poly :=
  poly (-114726784278288) 652213807728 (-119305347)

def coordD : Poly :=
  poly 1324473818080 (-620267928) (-988036)

def shiftBy (p : Poly) (r : Zed) :=
  poly (pc p * unitTime * unitTime + pl p * unitTime * r + ps p * r * r)
       (pl p * unitTime + 2 * ps p * r) (ps p)

def curve (p : Poly) (i : Zed) :=
  shiftBy p (nominal i)

def combine (p q : Poly) (s t : Zed) :=
  poly (s*pc p+t*pc q) (s*pl p+t*pl q) (s*ps p+t*ps q)

def lowGap (p : Poly) (i c : Zed) :=
  combine (curve p i) (curve coordD i) (2*tenScale) (1-2*c)

def highGap (p : Poly) (i c : Zed) :=
  combine (curve coordD i) (curve p i) (1+2*c) (0-2*tenScale)

def critical : Poly :=
  lowGap coordY 9942 (zy readt)

def offset : Zed :=
  225856570179758560000000000000000000000

def rate : Zed :=
  11967159282897872341179393600000000000

def bow : Zed :=
  4088914826036653396

def atI (p : Poly) (j : Zed) :=
  pc p+pl p*j+ps p*j*j

def secure (p : Poly) :=
  bothI (strictI 0 (atI p (0-windowSize)))
    (bothI (strictI 0 (pc p - ps p*windowSize*windowSize))
           (strictI 0 (atI p windowSize)))

def steady (i : Zed) (p : XY Zed) :=
  bothI (secure (curve coordD i))
   (bothI (secure (lowGap coordX i (zx p))) (bothI (secure (highGap coordX i (zx p)))
   (bothI (secure (lowGap coordY i (zy p))) (secure (highGap coordY i (zy p))))))

def safeFour : Prop :=
  bothI (steady 58 readp) (bothI (steady 1724 readq)
   (bothI (steady 5234 readr) (steady 8281 reads)))

def safeLast : Prop :=
  bothI (secure (curve coordD 9942)) (bothI (secure (lowGap coordX 9942 (zx readt)))
   (bothI (secure (highGap coordX 9942 (zx readt))) (bothI (secure (highGap coordY 9942 (zy readt)))
   (secure (lowGap coordY 9942 (zy readt-1))))))

def adjacent : XY Zed :=
  intPair (zx readt) (zy readt - 1)

def edgeData : Prop :=
  bothI (eqI (pc critical) offset) (bothI (eqI (pl critical) rate)
   (bothI (eqI (ps critical) (0-bow)) (bothI (strictI (bow * windowSize) rate)
   (bothI (strictI 0 (atI critical (-18))) (strictI (atI critical (-19)) 0)))))

def insideI (f z : XY Zed) :=
  bothI (strictI (absI (zx z - stepI * zx f)) span)
        (strictI (absI (zy z - stepI * zy f)) span)

def interior (p q r s t : XY Zed) :=
  bothI (insideI readp p) (bothI (insideI readq q) (bothI (insideI readr r)
    (bothI (insideI reads s) (insideI adjacent t))))

def mid (p : XY Zed) :=
  intPair (stepI * zx p) (stepI * zy p)

def ghost (p : XY Zed) (s : Zed) :=
  intPair (stepI * zx p + s) (stepI * zy p - s)

def cleanSet : Prop :=
  bothI (interior (mid readp) (mid readq) (mid readr) (mid reads) (mid adjacent))
   (bothI (validFit (mid readp) (mid readq) (mid readr) (mid reads) (mid adjacent))
          (strictI 0 (cut (mid readp) (mid readq) (mid readr) (mid reads) (mid adjacent))))

def tiltedSet : Prop :=
  bothI (interior (ghost readp 7) (ghost readq (-7)) (ghost readr 7) (ghost reads (-7)) (ghost adjacent 7))
   (bothI (validFit (ghost readp 7) (ghost readq (-7)) (ghost readr 7) (ghost reads (-7)) (ghost adjacent 7))
   (strictI (cut (ghost readp 7) (ghost readq (-7)) (ghost readr 7) (ghost reads (-7)) (ghost adjacent 7)) 0))

theorem four_law : safeFour := by
  unfold safeFour steady secure bothI strictI
  decide

theorem last_law : safeLast := by
  unfold safeLast secure bothI strictI
  decide

theorem edge_law : edgeData := by
  unfold edgeData eqI bothI strictI
  decide

theorem hyperbola_law : cleanSet := by
  unfold cleanSet interior insideI validFit eqI bothI strictI
  decide

theorem ellipse_law : tiltedSet := by
  unfold tiltedSet interior insideI validFit eqI bothI strictI
  decide
end ClockData
