import TenGuard
namespace TenReports
open TenGuard
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def tenPow (p : Nat) : Zed := (10:Int)^p
def trillion : Zed := 1000000000000
def absI (x : Zed) : Zed := x.natAbs
def divI (n d : Zed) : Zed := n/d
def strictI (a b : Zed) := a < b
def weakI (a b : Zed) := a ≤ b
def bothI (a b : Prop) := a ∧ b
def eqI (a b : Zed) := a = b
def impI (a b : Prop) := a → b
def intPair (x y : Zed) : XY Zed := (x,y)
def readp : XY Zed := (8440447670511,(-866180301128))
def readq : XY Zed := (8442286561037,(-865427474060))
def readr : XY Zed := (8446163200735,(-863841281942))
def reads : XY Zed := (8449531104290,(-862464207746))
def readt : XY Zed := (8451368066375,(-861713483130))
def centerp : XY Zed := (844044767051132,(-86618030112850))
def centerq : XY Zed := (844228656103656,(-86542747405950))
def centerr : XY Zed := (844616320073549,(-86384128194250))
def centers : XY Zed := (844953110428951,(-86246420774550))
def centert : XY Zed := (845136806637538,(-86171348313050))
def twin0 : XY Zed := (844044767051132,(-86618030112852))
def twin1 : XY Zed := (844228656103658,(-86542747405948))
def twin2 : XY Zed := (844616320073552,(-86384128194252))
def twin3 : XY Zed := (844953110428948,(-86246420774548))
def twin4 : XY Zed := (845136806637542,(-86171348313052))
def alternate : XY Zed := (844616320073552,(-86384128194253))
def span : Zed := 8
def stepI : Zed := 16
def tenScale : Zed := 10000000000
open Split
def detFull (p q r s t : XY Zed) := fullDet p q r s t
def cut (p q r s t : XY Zed) := deltaQ (lead p q r s t) (mix p q r s t) (tailQ p q r s t)
def major (p q r s t : XY Zed) := minor (diff p q) (diff p r) (diff p s) (diff p t)
def here (p q r s t u : XY Zed) := conic p q r s t u

def retained (i : Zed) :=
  13960000 - 497*i

def aRun (i : Zed) :=
  641*13960000 - retained i

def aRise (i : Zed) :=
  148*13960000 + retained i

def bRun (i : Zed) :=
  396*13960000 - retained i

def bRise (i : Zed) :=
  438*13960000 + retained i

def levelA (i : Zed) :=
  308*aRun i - 379*aRise i

def levelB (i : Zed) :=
  874*bRise i + 1078*bRun i

def rawX (i : Zed) :=
  bRun i * levelA i + aRun i * levelB i

def rawY (i : Zed) :=
  bRise i * levelA i - aRise i * levelB i

def den (i : Zed) :=
  2 * (aRun i * bRise i + aRise i * bRun i)

def strictRound (a b k : Zed) :=
  strictI (2 * absI (a - k*b)) b

def nearest (a b : Zed) :=
  divI (2*a+b) (2*b)

def reference (i : Zed) (c : XY Zed) :=
  bothI (strictRound (trillion * rawX i) (den i) (zx c))
        (strictRound (trillion * rawY i) (den i) (zy c))

def shareAt (s a b x y : Zed) :=
  bothI (strictRound (a*s) b (nearest (a*s) b))
    (bothI (strictRound (x*s) trillion (nearest (a*s) b))
           (strictRound (y*s) trillion (nearest (a*s) b)))

def onePoint (s i : Zed) (p q : XY Zed) :=
  bothI (shareAt s (rawX i) (den i) (zx p) (zx q))
        (shareAt s (rawY i) (den i) (zy p) (zy q))

def samePrint (s : Zed) :=
  bothI (onePoint s 58 twin0 twin0) (bothI (onePoint s 1724 twin1 twin1)
  (bothI (onePoint s 5234 twin2 alternate) (bothI (onePoint s 8281 twin3 twin3)
  (onePoint s 9942 twin4 twin4))))

def validFit (p q r s t : XY Zed) :=
  bothI (strictI 0 (absI (major p q r s t))) (bothI (strictI 0 (absI (detFull p q r s t)))
    (bothI (eqI (here p q r s t p) 0) (bothI (eqI (here p q r s t q) 0)
    (bothI (eqI (here p q r s t r) 0) (bothI (eqI (here p q r s t s) 0)
    (eqI (here p q r s t t) 0))))))

def difference (r : XY Zed) :=
  cut twin0 twin1 r twin3 twin4

def ReferenceLaw : Prop :=
  bothI (reference 58 centerp) (bothI (reference 1724 centerq) (bothI (reference 5234 centerr)
    (bothI (reference 8281 centers) (reference 9942 centert))))

def RivalsLaw : Prop :=
  bothI (validFit twin0 twin1 twin2 twin3 twin4)
   (bothI (validFit twin0 twin1 alternate twin3 twin4)
   (bothI (strictI 0 (difference twin2)) (bothI (strictI (difference alternate) 0)
    (bothI (eqI (zx alternate) (zx twin2)) (eqI (zy twin2 - zy alternate) 1)))))

def isBound (g f c : Zed) :=
  bothI (weakI (2*g*(c-1)) (2*f-1)) (weakI (2*f+1) (2*g*(c+1)))

def reported (g n d f : Zed) :=
  weakI (2 * absI (g*n - f*d)) d

def tenBand (a : Zed) :=
  iv (stepI*a-span) (stepI*a+span)

def tenBox (p : XY Zed) :=
  rect (tenBand (zx p)) (tenBand (zy p))

def fineBox (p : XY Zed) :=
  rect (unitBox (zx p)) (unitBox (zy p))

def tenReference (i : Zed) (p : XY Zed) :=
  bothI (strictRound (tenScale * rawX i) (den i) (zx p))
    (strictRound (tenScale * rawY i) (den i) (zy p))

def TenLaw : Prop :=
  bothI (tenReference 58 readp)
    (bothI (tenReference 1724 readq)
    (bothI (tenReference 5234 readr)
    (bothI (tenReference 8281 reads)
    (tenReference 9942 readt))))

def ScheduleLaw : Prop :=
  bothI (strictI 0 58)
    (bothI (strictI 58 1724)
    (bothI (strictI 1724 5234)
    (bothI (strictI 5234 8281)
    (bothI (strictI 8281 9942)
    (bothI (strictI 9942 10000)
    (TenLaw))))))

def partition : Split :=
  (ty (-13787415730080)
   (py (-13858884818048)
     (ty (-13787415730084)
       (py (-13858884818052)
         (tx 135221889062000
           leaf
           (px 135047162728176
             leaf
             (ty (-13787415730086)
               (py (-13858884818054)
                 (tx 135221889062004
                   leaf
                   (px 135047162728180
                     leaf
                     (ty (-13787415730087)
                       (py (-13858884818055)
                         (tx 135221889062006
                           leaf
                           (px 135047162728182
                             leaf
                             leaf))
                         leaf)
                       leaf)))
                 leaf)
               leaf)))
         leaf)
       (py (-13858884818052)
         leaf
         leaf))
     leaf)
   leaf)

def LeafLaw : Prop :=
  yes (checkSplit partition (tenBox readp) (tenBox readq) (tenBox readr) (tenBox reads) (tenBox readt))

def WholeLaw : Prop :=
  yes (checkSplit leaf (fineBox centerp) (fineBox centerq) (fineBox centerr) (fineBox centers) (fineBox centert))

theorem reference_law : ReferenceLaw := by
  unfold ReferenceLaw reference bothI strictRound strictI
  decide

theorem rivals_law : RivalsLaw := by
  unfold RivalsLaw validFit bothI strictI eqI
  decide

private theorem coarse_facts :
    samePrint (tenPow 0) ∧
    samePrint (tenPow 1) ∧
    samePrint (tenPow 2) ∧
    samePrint (tenPow 3) ∧
    samePrint (tenPow 4) ∧
    samePrint (tenPow 5) ∧
    samePrint (tenPow 6) ∧
    samePrint (tenPow 7) ∧
    samePrint (tenPow 8) ∧
    samePrint (tenPow 9) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold samePrint onePoint shareAt bothI strictRound strictI; decide

theorem coarse_law (p : Nat) (lt : p<10) : samePrint (tenPow p) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := coarse_facts
  by_cases h0 : p=0
  · subst p; exact a
  by_cases h1 : p=1
  · subst p; exact b
  by_cases h2 : p=2
  · subst p; exact c
  by_cases h3 : p=3
  · subst p; exact d
  by_cases h4 : p=4
  · subst p; exact e
  by_cases h5 : p=5
  · subst p; exact f
  by_cases h6 : p=6
  · subst p; exact g
  by_cases h7 : p=7
  · subst p; exact h
  by_cases h8 : p=8
  · subst p; exact i
  by_cases h9 : p=9
  · subst p; exact j
  omega

theorem reversal_law : samePrint (tenPow 11) := by
  unfold samePrint onePoint shareAt bothI strictRound strictI
  decide

theorem ten_law : TenLaw := by
  unfold TenLaw tenReference bothI strictRound strictI
  decide

theorem schedule_law : ScheduleLaw := by
  refine ⟨?_,?_,?_,?_,?_,?_,ten_law⟩
  all_goals unfold strictI;decide

theorem leaf_law : LeafLaw := by rfl
theorem whole_law : WholeLaw := by rfl

theorem band_law (n d c f g : Int) (base : strictRound n d c)
    (ok : reported g n d f) (size : 1≤g) : isBound g f c := by
  unfold strictRound strictI at base
  unfold reported weakI at ok
  change 2 * ((n-c*d).natAbs:Int) < d at base
  change 2 * ((g*n-f*d).natAbs:Int) ≤ d at ok
  have hd : 0<d := by omega
  have le : -d < 2*(n-c*d) ∧ 2*(n-c*d)<d := by omega
  have hi : -d ≤ 2*(g*n-f*d) ∧ 2*(g*n-f*d)≤d := by omega
  unfold isBound weakI bothI
  by_cases h : g=1
  · subst g
    have same : f=c := by
      by_cases a : f<c
      · have r := Int.mul_le_mul_of_nonneg_right (show f+1 ≤ c by omega) (Int.le_of_lt hd)
        grind
      by_cases a : c<f
      · have r := Int.mul_le_mul_of_nonneg_right (show c+1 ≤ f by omega) (Int.le_of_lt hd)
        grind
      grind
    subst f;grind
  · have m := Int.mul_lt_mul_of_pos_left le.1 (show 0<g by omega)
    have k := Int.mul_lt_mul_of_pos_left le.2 (show 0<g by omega)
    have l := Int.mul_le_mul_of_nonneg_right (show 2≤g by omega) (Int.le_of_lt hd)
    constructor <;> apply Int.le_of_mul_le_mul_right _ hd <;> grind

theorem decimal_law (k : Nat) : 1 ≤ tenPow k ∧ tenPow (12+k) = trillion*tenPow k := by
  unfold tenPow
  rw [Int.pow_add]
  have h : (0:Int)<10^k := Int.pow_pos (by decide)
  exact ⟨h, rfl⟩
end TenReports
