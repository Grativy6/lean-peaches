import Domains

noncomputable section
namespace SixPoints
open CollisionRing WindowBridge WindowBridge.Domains

abbrev Point := CollisionRing.V
structure Coeff where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def value (q : Coeff) (p : Point) : ℝ :=
  q.a*(p 0)^2 + q.b*(p 1)^2 + q.c*(p 2)^2 +
  q.d*(p 0)*(p 1) + q.e*(p 0)*(p 2) + q.f*(p 1)*(p 2)

def allPoint (P : Point → Prop) := ∀ v, P v
def somePoint (P : Point → Prop) := ∃ v, P v
def allScale (P : ℝ → Prop) := ∀ t, P t
def allCoeff (P : Coeff → Prop) := ∀ q, P q
def allRegion (P : Region → Prop) := ∀ d, P d
def eqR (u v : ℝ) := u=v
def zero := (0 : ℝ)
def two := (2 : ℝ)
def mul (u v : ℝ) := u*v
def add (u v : ℝ) := u+v
def both (p q : Prop) := p ∧ q
def implies (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def deny (p : Prop) := ¬ p
def planeOrMore (d : Region) := rank .plane ≤ rank d
def member (d : Region) (v : Point) := v ∈ inputs d
def plane (v : Point) := RoomA.InPlane v
def ringPoint (v : Point) := onCircle v
def original (v : Point) := lastX v
def edited (v : Point) := RoomA.CircleOnly v
def residual (v : Point) := edited v - original v
def scale (t : ℝ) (v : Point) := t • v
def cubic (v : Point) := residual v * (v 0 - 4*v 2)
def pA : Point := !₂[9/2,0,0]
def pB : Point := !₂[9/4,9/4,0]
def pC : Point := !₂[18/5,0,9/5]
def pD : Point := !₂[2,2,1]
def pE : Point := !₂[4,1,-1]
def extra := RoomA.testPoint
def missed : Point := !₂[0,0,9]
def someScale (P : ℝ → Prop) := ∃ t, P t
def samePoint (p q : Point) := p = q
def planeEdit := WindowBridge.Meaning.OnPlane
def origin : Point := 0

def FailureLaw : Prop :=
allRegion (fun g => implies (planeOrMore g)
  (somePoint (fun v => both (member g v)
    (both (eqR (original v) two) (eqR (edited v) zero)))))

def PointLaw : Prop :=
both (plane extra) (both (eqR (original extra) two) (eqR (edited extra) zero))

def PlaneLaw : Prop :=
allPoint (fun v => implies (plane v)
  (iffP (eqR (edited v) (original v)) (ringPoint v)))

def ScaleLaw : Prop :=
allPoint (fun v => implies (ringPoint v) (allScale (fun t =>
  eqR (edited (scale t v)) (original (scale t v)))))

def FiveLaw : Prop :=
both (ringPoint pA) (both (ringPoint pB) (both (ringPoint pC)
  (both (ringPoint pD) (ringPoint pE))))

def vanishes : Coeff → Prop :=
fun q => both (eqR (value q pA) zero) (both (eqR (value q pB) zero)
  (both (eqR (value q pC) zero) (both (eqR (value q pD) zero)
    (eqR (value q pE) zero))))

def ResidualLaw : Prop :=
allCoeff (fun q => implies (vanishes q) (allPoint (fun v =>
  eqR (add (mul two (value q v)) (mul (value q extra) (residual v))) zero)))

def forces : Point → Prop :=
fun w => allCoeff (fun q => implies (vanishes q)
  (implies (eqR (value q w) zero) (allPoint (fun v => eqR (value q v) zero))))

def SixthLaw : Prop :=
allPoint (fun w => iffP (forces w) (deny (eqR (residual w) zero)))

def EnoughLaw : Prop :=
forces extra

def CubicLaw : Prop :=
both (allPoint (fun v => implies (ringPoint v)
  (allScale (fun t => eqR (cubic (scale t v)) zero))))
  (both (allScale (fun t => eqR (cubic (scale t extra)) zero))
    (both (plane missed) (deny (eqR (cubic missed) zero))))

def swept : Point → Prop :=
fun v => somePoint (fun b => both (ringPoint b)
  (someScale (fun t => samePoint v (scale t b))))

def ConeLaw : Prop :=
allPoint (fun v => iffP (eqR (residual v) zero) (swept v))

def ChoiceLaw : Prop :=
allPoint (fun v => iffP (forces v) (deny (swept v)))

def AffineLaw : Prop :=
both (allPoint (fun v => implies (plane v) (eqR (planeEdit v) (original v))))
     (deny (eqR (planeEdit origin) (original origin)))

theorem failure_law : FailureLaw := by
  intro g p
  exact WindowBridge.Domains.circle_failure g p

theorem point_law : PointLaw := by
  exact RoomA.separator

theorem plane_law : PlaneLaw := by
  intro v h
  exact RoomA.exact_on_plane v h

theorem scale_law : ScaleLaw := by
  intro v h t
  exact RoomA.scaled_circle v h t

theorem five_law : FiveLaw := by
  have criterion (p : Point) (hp : RoomA.InPlane p) (h : RoomA.CircleOnly p = lastX p) :
      ringPoint p := (RoomA.exact_on_plane p hp).mp h
  refine ⟨criterion pA ?_ ?_, criterion pB ?_ ?_, criterion pC ?_ ?_,
    criterion pD ?_ ?_, criterion pE ?_ ?_⟩ <;>
    norm_num [pA, pB, pC, pD, pE, RoomA.InPlane, RoomA.CircleOnly, lastX]

theorem residual_law : ResidualLaw := by
  rintro ⟨a,b,c,d,e,f⟩ ⟨ha,hb,hc,hd,he⟩ v
  norm_num [eqR, zero, pA, pB, pC, pD, pE, value] at ha hb hc hd he
  have aa : a = 0 := by linarith
  have bb : b = -2*e := by linarith
  have cc : c = -2*e := by linarith
  have dd : d = 2*e := by linarith
  have ff : f = 0 := by linarith
  simp [eqR, add, mul, two, zero, value, aa, bb, cc, dd, ff, extra, RoomA.testPoint,
    residual, edited, original, RoomA.CircleOnly, lastX]
  ring

def rival : Coeff := ⟨0,2,2,-2,-1,0⟩

theorem as_form (v : Point) : value rival v = residual v := by
  simp [value,rival,residual,edited,original,RoomA.CircleOnly,lastX]
  ring

theorem rival_five : vanishes rival := by
  have zeroAt (v : Point) (p : ringPoint v) : value rival v = zero := by
    rw [as_form, residual]
    exact sub_eq_zero.mpr (RoomA.on_circle v p)
  obtain ⟨a,b,c,d,e⟩ := five_law
  exact ⟨zeroAt _ a,zeroAt _ b,zeroAt _ c,zeroAt _ d,zeroAt _ e⟩

theorem off : residual extra ≠ zero := by
  have orig : original extra = 2 := point_law.2.1
  have edit : edited extra = 0 := point_law.2.2
  norm_num [residual, orig, edit, zero]

theorem sixth_law : SixthLaw := by
  intro w
  constructor
  · intro ok eq
    have bad := ok rival rival_five ((as_form w).trans eq) extra
    exact off ((as_form extra).symm.trans bad)
  · intro better q five pass v
    have h := residual_law q five w
    have g := residual_law q five v
    simp only [eqR, zero, two, add, mul] at h g
    rw [show value q w = 0 from pass, mul_zero, zero_add] at h
    have e := (mul_eq_zero.mp h).resolve_right better
    rw [e,zero_mul,add_zero] at g
    exact (mul_eq_zero.mp g).resolve_left (by norm_num)

theorem enough_law : EnoughLaw := by
  exact (sixth_law extra).mpr off

theorem cubic_law : CubicLaw := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v on t
    have h : edited (scale t v) = original (scale t v) := scale_law v on t
    simp [eqR, cubic, residual, h, zero]
  · intro t
    apply mul_eq_zero.mpr
    right
    simp [scale, extra, RoomA.testPoint]
    ring
  · norm_num [plane, RoomA.InPlane, missed]
  · norm_num [deny, eqR, cubic, missed, zero, residual, edited, original, RoomA.CircleOnly, lastX]

theorem scale_residual (v : Point) (t : ℝ) :
    residual (scale t v) = t^2 * residual v := by
  simp [scale, residual, edited, original, RoomA.CircleOnly, lastX]
  ring

theorem cone_law : ConeLaw := by
  intro v
  constructor
  · intro hit
    have h : residual v = 0 := hit
    let l := 2*v 0 + 2*v 1 + v 2
    by_cases nothing : l = 0
    · have sum : (v 0)^2+(v 1)^2+(v 2)^2 = 0 := by
        change 2*v 0+2*v 1+v 2 = 0 at nothing
        unfold residual edited RoomA.CircleOnly original lastX at h
        rw [nothing] at h
        linarith
      have eq : v = 0 := by
        ext i
        fin_cases i <;> simp <;> apply sq_eq_zero_iff.mp <;>
          linarith only [sum,sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
      refine ⟨pA, five_law.1, 0, ?_⟩
      simp [samePoint, scale, eq]
    · let t := 9/l
      have inPlane : RoomA.InPlane (scale t v) := by
        unfold RoomA.InPlane
        simp only [scale, PiLp.smul_apply, smul_eq_mul]
        calc
          _ = t*l := by unfold l; ring
          _ = 9 := div_mul_cancel₀ _ nothing
      have agree : residual (scale t v) = 0 := by rw [scale_residual, h, mul_zero]
      refine ⟨scale t v,(RoomA.exact_on_plane _ inPlane).mp (sub_eq_zero.mp agree), l/9, ?_⟩
      change v = (l/9 : ℝ) • t • v
      rw [smul_smul, show l/9*t = 1 from by unfold t; field_simp, one_smul]
  · rintro ⟨b,p,t,e⟩
    unfold samePoint at e
    subst v
    exact sub_eq_zero.mpr (scale_law b p t)

theorem choice_law : ChoiceLaw := by
  intro v
  exact (sixth_law v).trans (not_congr (cone_law v))

theorem affine_law : AffineLaw := by
  constructor
  · intro v p
    exact (Meaning.on_plane_iff v).mpr p
  · norm_num [deny, eqR, planeEdit, original, Meaning.OnPlane, origin, lastX]

end SixPoints
