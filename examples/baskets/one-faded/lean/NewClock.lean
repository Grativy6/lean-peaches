import FourSigns
import ImageForm
import ConicClock
import WallTimes
import TimeBoxes
import ClockFaces
import ThreeKnots
import FourY
import ThreeX
import Secants
import Parabola
import FewValues
import PickEvents
import BowForm
import Cap
import BandTable
import TileChoice
import SwapY
import FourRivals
import AllFour
import FineWindows
import OneAway
import Bump
import FineRates
noncomputable section
namespace NewClock
open ClockAlgebra ClockRank Crossings FourSigns ImageForm ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable TileChoice SwapY FourRivals AllFour FineWindows OneAway Bump FineRates
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192


def tilt (a b c : K) :=
  2500000000*turnRate originX a b c / sec originX b c

def newD (a b c e : K) :=
  shift base a b (-2500000000) (tilt b c e)

def lead (p h : Q) (a b : K) :=
  val h b*sec p a b

def nextTerm (p h : Q) (a b c : K) :=
  step h b c*sec p a b+val h c*turnRate p a b c

def follow (p h : Q) (a b c : K) :=
  lifted h a b (ratio p base a) (lead p h a b) (nextTerm p h a b c)

def Light (h : Q) :=
  (∀ t : K, 0≤t → t≤1 → 1300000000000<val h t ∧ val h t<1400000000000) ∧
  (∀ s t : K, 0≤s → s≤1 → 0≤t → t≤1 → -4000000000<step h s t ∧ step h s t<4000000000)

theorem tune_law (a b c : K) (x : 0≤a) (y : a<b) (z : b<c) (v : c≤1) :
    2870000<tilt a b c ∧ tilt a b c<3300000 ∧
    tilt a b c*sec originX b c=2500000000*turnRate originX a b c := by
  obtain ⟨u,w,_⟩ := finer_law b c (by linarith) z v
  obtain ⟨l,r,_⟩ := steeper_law a b c x y z v
  have p : 0<sec originX b c := by linarith
  unfold tilt
  rw [lt_div_iff₀ p,div_lt_iff₀ p,div_mul_cancel₀ _ p.ne']
  exact ⟨by linarith,by linarith,rfl⟩

theorem shape_law (a b c e : K) (w : 0≤a) (x : a<b) (y : b<c) (z : c<e) (v : e≤1) :
    Light (newD a b c e) ∧ area (newD a b c e) < 0 := by
  obtain ⟨u,t,_⟩ := tune_law b c e (by linarith) y z v
  let d := newD a b c e
  have first : 1320000000000<qa d ∧ qa d<1340000000000 := by
    have ab : 0≤a*b ∧ a*b≤1 := by constructor <;> nlinarith
    have p : 0≤a*b*tilt b c e ∧ a*b*tilt b c e≤3300000 := by constructor <;> nlinarith
    simp only [d,newD,shift,base,qa,mkQ]
    constructor <;> linarith
  have mid : -3130000000<qb d ∧ qb d<0 := by
    have s : 0≤a+b ∧ a+b≤2 := by constructor <;> linarith
    simp only [d,newD,shift,base,qb,mkQ]
    constructor <;> nlinarith
  have last : 1880000<qc d ∧ qc d<2400000 := by
    simp only [d,newD,shift,base,qc,mkQ]
    constructor <;> linarith
  change Light d ∧ area d < 0
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s l h
    have q : 0≤s*s ∧ s*s≤1 := by constructor <;> nlinarith
    unfold val
    constructor <;> nlinarith
  · intro r s l h i k
    have q : 0≤r+s ∧ r+s≤2 := by constructor <;> linarith
    unfold step
    constructor <;> nlinarith
  · unfold area
    nlinarith

theorem legal_law (h : Q) (lit : Light h) : Legal h := by
  intro t l r
  linarith [(lit.1 t l r).1]

theorem rises_law (h : Q) (lit : Light h) (a b q u v : K) (l : 0≤a) (o : a<b) (r : b≤1)
    (j : 500000000000<u) (k : u<1700000000000) (m : -25000000000<v) (g : v<25000000000) :
    Rising (lifted h a b q u v) h := by
  intro s t ps lt hi
  obtain ⟨loD,hiD⟩ := lit.1 s ps (by linarith)
  obtain ⟨loT,hiT⟩ := lit.2 s t ps (by linarith) (by linarith) hi
  have j1 : |s+t-a-b|≤2 := by rw [abs_le];constructor <;> linarith
  have j2 : |s-a|≤1 := by rw [abs_le];constructor <;> linarith
  have j3 : |s-b|≤1 := by rw [abs_le];constructor <;> linarith
  have j4 : |v|≤25000000000 := by rw [abs_le];constructor <;> linarith
  have j5 : |v*(s+t-a-b)|≤50000000000 := by
    rw [abs_mul]
    nlinarith [abs_nonneg v]
  have j6 : |(s-b)*v|≤25000000000 := by
    rw [abs_mul]
    nlinarith [abs_nonneg v]
  have j7 : |swingTerm a b u v s| ≤ 1800000000000 := by
    have p := abs_le.mp j6
    have q1 : |u+(s-b)*v|≤1800000000000 := by rw [abs_le];constructor <;> linarith
    unfold swingTerm;rw [abs_mul]
    nlinarith [abs_nonneg (s-a)]
  have j8 : |step h s t|≤4000000000 := by rw [abs_le];constructor <;> linarith
  have j9 : |swingTerm a b u v s*step h s t|≤7200000000000000000000 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (swingTerm a b u v s)]
  have y0 : 450000000000≤u+v*(s+t-a-b) := by linarith [(abs_le.mp j5).1]
  have y1 := mul_le_mul y0 loD.le (by norm_num) (by linarith)
  unfold stride
  rw [Bump.stride_law]
  exact mul_pos (by linarith) (by linarith [(abs_le.mp j9).2])

theorem follow_law (p h : Q) (lit : Light h) (a b c : K) (x : 0≤a) (y : a<b) (z : b<c) (v : c≤1)
    (row : p=originX ∨ p=originY) : Rising (follow p h a b c) h := by
  obtain ⟨lx,ux,ly,uy⟩ := range_law a b x y (by linarith)
  obtain ⟨rx,tx,ry,ty⟩ := rate_law a b c x y z v
  have s : 2/5<sec p a b ∧ sec p a b<6/5 := by rcases row with rfl|rfl <;> constructor <;> linarith
  have k : -(1/100)<turnRate p a b c ∧ turnRate p a b c<1/100 := by
    rcases row with rfl|rfl <;> constructor <;> linarith
  obtain ⟨b0,b1⟩ := lit.1 b (by linarith) (by linarith)
  obtain ⟨c0,c1⟩ := lit.1 c (by linarith) v
  obtain ⟨l,r⟩ := lit.2 b c (by linarith) (by linarith) (by linarith) v
  have d : -5000000000<step h b c*sec p a b ∧ step h b c*sec p a b<5000000000 := by
    constructor <;> nlinarith only [s,l,r]
  have e : -15000000000<val h c*turnRate p a b c ∧ val h c*turnRate p a b c<15000000000 := by
    constructor <;> nlinarith only [k,c0,c1]
  apply rises_law _ lit _ _ _ _ _ x y (by linarith)
  · unfold lead;nlinarith only [s,b0,b1]
  · unfold lead;nlinarith only [s,b0,b1]
  · unfold nextTerm;linarith only [d,e]
  · unfold nextTerm;linarith only [d,e]

theorem matches_law (p h : Q) (a b c : K) (x : 0≤a) (y : a<b) (z : b<c) (v : c≤1) :
    val (follow p h a b c) a=val h a*ratio p base a ∧
    val (follow p h a b c) b=val h b*ratio p base b ∧
    val (follow p h a b c) c=val h c*ratio p base c := by
  have e := Secants.first_law p a b x y (by linarith)
  have f := Secants.first_law p b c (by linarith) z v
  rw [Secants.second_law p a b c x y z v] at f
  unfold follow lead nextTerm
  constructor
  · rw [lift_law];unfold swingTerm;ring
  constructor
  · rw [lift_law]
    unfold swingTerm
    linarith only [congrArg (fun t => val h b*t) e]
  · rw [Bump.third_law]
    congr 1
    linarith only [e,f]
end NewClock
