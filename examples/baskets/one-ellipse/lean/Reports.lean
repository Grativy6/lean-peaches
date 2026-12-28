import Guard
namespace Reports
open Guard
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
def twin0 : XY Zed := (844038366464110,-86620650942420)
def twin1 : XY Zed := (844314333993230,-86507680669780)
def twin2 : XY Zed := (844590465733440,-86394703248043)
def twin3 : XY Zed := (844866761819780,-86281718643070)
def twin4 : XY Zed := (845143222387440,-86168726820740)
def alternate : XY Zed := (844590465733440,-86394703248044)
def detFull (p q r s t : XY Zed) := fullDet p q r s t
def cut (p q r s t : XY Zed) := deltaQ (lead p q r s t) (mix p q r s t) (tailQ p q r s t)
def major (p q r s t : XY Zed) := minor (diff p q) (diff p r) (diff p s) (diff p t)
def here (p q r s t u : XY Zed) := conic p q r s t u

def retained (i : Zed) :=
  5584 - 497*i

def aRun (i : Zed) :=
  641*5584 - retained i

def aRise (i : Zed) :=
  148*5584 + retained i

def bRun (i : Zed) :=
  396*5584 - retained i

def bRise (i : Zed) :=
  438*5584 + retained i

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
  bothI (onePoint s 0 twin0 twin0) (bothI (onePoint s 1 twin1 twin1)
  (bothI (onePoint s 2 twin2 alternate) (bothI (onePoint s 3 twin3 twin3)
  (onePoint s 4 twin4 twin4))))

def validFit (p q r s t : XY Zed) :=
  bothI (strictI 0 (absI (major p q r s t))) (bothI (strictI 0 (absI (detFull p q r s t)))
    (bothI (eqI (here p q r s t p) 0) (bothI (eqI (here p q r s t q) 0)
    (bothI (eqI (here p q r s t r) 0) (bothI (eqI (here p q r s t s) 0)
    (eqI (here p q r s t t) 0))))))

def difference (r : XY Zed) :=
  cut twin0 twin1 r twin3 twin4

def ReferenceLaw : Prop :=
  bothI (reference 0 centerp) (bothI (reference 1 centerq) (bothI (reference 2 centerr)
    (bothI (reference 3 centers) (reference 4 centert))))

def RivalsLaw : Prop :=
  bothI (validFit twin0 twin1 twin2 twin3 twin4)
   (bothI (validFit twin0 twin1 alternate twin3 twin4)
   (bothI (strictI 0 (difference twin2)) (bothI (strictI (difference alternate) 0)
    (bothI (eqI (zx alternate) (zx twin2)) (eqI (zy twin2 - zy alternate) 1)))))

def isBound (g f c : Zed) :=
  bothI (weakI (2*g*(c-1)) (2*f-1)) (weakI (2*f+1) (2*g*(c+1)))

def reported (g n d f : Zed) :=
  weakI (2 * absI (g*n - f*d)) d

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
    samePrint (tenPow 9) ∧
    samePrint (tenPow 10) ∧
    samePrint (tenPow 11) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals unfold samePrint onePoint shareAt bothI strictRound strictI; decide

theorem coarse_law (p : Nat) (lt : p<12) : samePrint (tenPow p) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := coarse_facts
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
  by_cases h10 : p=10
  · subst p; exact k
  by_cases h11 : p=11
  · subst p; exact l
  omega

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
end Reports
