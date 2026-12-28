import OptimalJoint
namespace Hyperbola
open SunflowerGaps OneBend BentTrial GentleTurn Clearance FiveCorners SevenGate PivotBound MovingJoint TwoMidpoints OptimalJoint

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def h687 : Zed := 687
def h204 : Zed := 204
def h141336 : Zed := 141336
def h296 : Zed := 296
def h1282 : Zed := 1282
def h809700 : Zed := 809700
def h876 : Zed := 876
def h792 : Zed := 792
def h290 : Zed := 290
def h1623 : Zed := 1623
def h245 : Zed := 245
def h274110 : Zed := 274110
def h198825 : Zed := 198825
def h131857839 : Zed := 131857839
def h580 : Zed := 580
def h163709175 : Zed := 163709175
def h4 : Zed := 4
def h2 : Zed := 2
def centerX : Zed := 542304780
def deltaH : Zed := 2918329
def levelH : Zed := 534938164808790960
def westX : Zed := -379
def blueX : Zed := 437
def blueY : Zed := -539
def poleX : Zed := -891
def poleY : Zed := 483

def Sq : Zed → Zed :=
fun z => mulZ z z

def U : Zed → Zed → Zed → Zed :=
fun t x y => addZ (double (subZ x y)) (mulZ h687 t)

def V : Zed → Zed → Zed → Zed :=
fun t x y => addZ (double (addZ x y)) (mulZ h204 t)

def P : Zed → Zed → Zed → Zed :=
fun t x y => subZ (subZ (mulZ h141336 t) (mulZ h296 x)) (mulZ h1282 y)

def Q : Zed → Zed → Zed → Zed :=
fun t x y => addZ (subZ (mulZ h809700 t) (mulZ h876 x)) (mulZ h792 y)

def F : Zed → Zed → Zed → Zed :=
fun t x y => subZ (addZ
    (subZ (subZ (mulZ h290 (Sq x)) (mulZ h1623 (mulZ x y))) (mulZ h245 (Sq y)))
    (subZ (mulZ h274110 (mulZ t y)) (mulZ h198825 (mulZ t x))))
    (mulZ h131857839 (Sq t))

def Along : Zed → Zed → Zed → Zed :=
fun t x y => subZ (subZ (mulZ h580 x) (mulZ h1623 y)) (mulZ h198825 t)

def Across : Zed → Zed → Zed → Zed :=
fun t _x y => addZ (mulZ deltaH y) (mulZ h163709175 t)

def Level : Zed → Zed → Zed → Prop :=
fun t x y => eqZ (subZ (mulZ deltaH (Sq (Along t x y))) (Sq (Across t x y))) (mulZ levelH (Sq t))

def Curve : Zed → Zed → Zed → Prop :=
fun t x y => eqZ (F t x y) zz

def ArcHere : Zed → Zed → Zed → Prop :=
fun t x y => both (ltZ zz t) (both (Curve t x y) (Domain (U t x y) (P t x y)))

def MeetWidth : Zed → Zed → Zed → Zed → Zed → Prop :=
fun d e t x y => both (Domain d e) (HingeAt d e t x y)

def EliminationLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  eqZ (subZ (mulZ (P t x y) (V t x y)) (mulZ (Q t x y) (U t x y))) (mulZ h4 (F t x y)))))

def SystemLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun t => allZ (fun x => allZ (fun y =>
  iffP (Rails d e t x y) (both
   (eqZ (mulZ d (P t x y)) (mulZ e (U t x y)))
   (eqZ (mulZ d (Q t x y)) (mulZ e (V t x y)))))))))

def SignatureLaw : Prop :=
both (eqZ (addZ (Sq h1623) (mulZ h4 (mulZ h290 h245))) deltaH)
   (both (ltZ zz deltaH) (both (ltZ zz levelH) (ltZ zz (mulZ h580 deltaH))))

def NormalLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  iffP (Curve t x y) (Level t x y))))

def AxisLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  both (eqZ (subZ (mulZ deltaH (Along t x y))
    (mulZ h580 (subZ (mulZ deltaH x) (mulZ centerX t)))) (negZ (mulZ h1623 (Across t x y))))
   (eqZ (Across t x y) (addZ (mulZ deltaH y) (mulZ h163709175 t))))))

def SideLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun t => allZ (fun x => allZ (fun y =>
  imp (ltZ zz t) (imp (MeetWidth d e t x y) (both (ltZ zz (U t x y)) (ltZ zz (Along t x y)))))))))

def ArcLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  iffP (Reached t x y) (ArcHere t x y))))

def InverseLaw : Prop :=
allZ (fun t => allZ (fun x => allZ (fun y =>
  imp (Reached t x y) (MeetWidth (U t x y) (P t x y) t x y))))

def ReadLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun t => allZ (fun x => allZ (fun y =>
  imp (ltZ zz t) (imp (MeetWidth d e t x y)
   (eqZ (mulZ (subZ d e) (U t x y)) (mulZ d (subZ (U t x y) (P t x y))))))))))

def SingleLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b => allZ (fun t => allZ (fun x => allZ (fun y =>
  imp (ltZ zz t) (imp (MeetWidth d e t x y) (imp (MeetWidth a b t x y)
    (eqZ (mulZ d b) (mulZ a e)))))))))))

def PivotLaw : Prop :=
both (Curve h2 westX c308) (both (Curve whole blueX blueY)
   (both (ltZ (Along h2 westX c308) zz) (ltZ zz (Along whole blueX blueY))))

def OutsideLaw : Prop :=
both (deny (Reached h2 westX c308)) (deny (Reached whole blueX blueY))

def PoleLaw : Prop :=
both (Curve h4 poleX poleY) (both (eqZ (U h4 poleX poleY) zz)
  (both (eqZ (V h4 poleX poleY) zz) (deny (eqZ (P h4 poleX poleY) zz))))

theorem elimination_law : EliminationLaw := by
  intro t x y
  unfold F P Q U V Sq h4 h687 h204 h141336 h296 h1282 h809700 h876 h792
    h290 h1623 h245 h274110 h198825 h131857839 eqZ double addZ subZ mulZ
  grind

theorem system_law : SystemLaw := by
  intro d e t x y
  unfold Rails iffP both eqZ P Q U V LevelA LevelB XA YA XB YB
    h687 h204 h141336 h296 h1282 h809700 h876 h792 c308 m379 c874 c1078
    xA0 yA0 xB0 yB0 double addZ subZ mulZ
  grind

theorem signature_law : SignatureLaw := by
  unfold SignatureLaw both eqZ ltZ
  decide

theorem normal_law : NormalLaw := by
  intro t x y
  have k : deltaH*Sq (Along t x y) - Sq (Across t x y) - levelH*Sq t =
      3385261640*F t x y := by
    unfold F Along Across Sq h290 h1623 h245 h274110 h198825 h131857839
      deltaH h580 h163709175 levelH addZ subZ mulZ
    grind
  unfold Curve Level iffP eqZ subZ mulZ zz
  grind

theorem axis_law : AxisLaw := by
  intro t x y
  unfold both eqZ Along Across deltaH h580 h1623 h198825 h163709175 centerX negZ addZ subZ mulZ
  grind

private theorem positive {d e : Int} (dom : Domain d e) : 0 < Rise d e := by
  have s := shape_law _ _ dom
  change 0 < Run d e ∧ 9*Run d e < 5*Rise d e at s
  grind

private theorem oblique {d e : Int} (dom : Domain d e) :
    0 < U (2 * Rise d e) (HX d e) (HY d e) ∧
    0 < Along (2 * Rise d e) (HX d e) (HY d e) := by
  change 0<d ∧ 899*d≤1396*e ∧ e≤d at dom
  have dd := Int.mul_pos dom.1 dom.1
  have de := Int.mul_nonneg (Int.le_of_lt dom.1) (show 0≤e by grind)
  have ee := Int.mul_nonneg (show 0≤e by grind) (show 0≤e by grind)
  have mx := Int.mul_le_mul_of_nonneg_left dom.2.2 (Int.le_of_lt dom.1)
  unfold U Along HX HY Rise LevelA LevelB XA YA XB YB h687 h580 h1623 h198825
    c308 m379 c874 c1078 xA0 yA0 xB0 yB0 double addZ subZ mulZ
  grind

theorem side_law : SideLaw := by
  rintro d e t x y pt ⟨dom,dx,dy⟩
  change 0<t at pt
  change 0<U t x y ∧ 0<Along t x y
  have k := Int.mul_pos (by decide : (0:Int)<2) (positive dom)
  change (Rise d e+Rise d e)*x=t*HX d e at dx
  change (Rise d e+Rise d e)*y=t*HY d e at dy
  obtain ⟨l,r⟩ := oblique dom
  have a := Int.mul_pos pt l
  have b := Int.mul_pos pt r
  simp only [U,Along,double,addZ,subZ,mulZ,h687,h580,h1623,h198825] at a b ⊢
  constructor <;> apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt k) <;> grind

private theorem decode {t x y : Zed} (ok : ArcHere t x y) :
    MeetWidth (U t x y) (P t x y) t x y := by
  obtain ⟨_,curve,dom⟩ := ok
  refine ⟨dom,(meeting_law _ _ _ _ _ dom).mp ((system_law _ _ _ _ _).mpr ?_)⟩
  have l := elimination_law t x y
  change F t x y = 0 at curve
  change P t x y*V t x y-Q t x y*U t x y = h4*F t x y at l
  rw [curve,Int.mul_zero] at l
  unfold both eqZ mulZ
  grind

theorem arc_law : ArcLaw := by
  intro t x y
  rw [show iffP = Iff by rfl,show Reached t x y ↔ Described t x y from trace_law t x y]
  constructor
  · rintro ⟨pt,d,e,dom,h⟩
    obtain ⟨a,b⟩ := (system_law _ _ _ _ _).mp ((meeting_law _ _ _ _ _ dom).mpr h)
    have pu := (side_law _ _ _ _ _ pt ⟨dom,h⟩).1
    change 0 < U t x y at pu
    change 0<d ∧ 899*d≤1396*e ∧ e≤d at dom
    unfold eqZ mulZ at a b
    have m := Int.mul_le_mul_of_nonneg_right dom.2.1 (Int.le_of_lt pu)
    have n := Int.mul_le_mul_of_nonneg_right dom.2.2 (Int.le_of_lt pu)
    refine ⟨pt,?_,pu,?_,?_⟩
    · have l := elimination_law t x y
      have a1 := congrArg (fun z => z * V t x y) a
      have b1 := congrArg (fun z => z * U t x y) b
      unfold eqZ mulZ subZ h4 at l
      have z : d*(P t x y*V t x y-Q t x y*U t x y) = 0 := by grind
      have r : P t x y*V t x y-Q t x y*U t x y = 0 := by
        apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt dom.1)
        rw [z, Int.mul_zero]
      change F t x y = 0
      grind
    · change 899 * U t x y ≤ 1396 * P t x y
      apply Int.le_of_mul_le_mul_left _ dom.1
      grind
    · change P t x y ≤ U t x y
      apply Int.le_of_mul_le_mul_left _ dom.1
      grind
  · intro ok
    exact ⟨ok.1,_,_,decode ok⟩

theorem inverse_law : InverseLaw := by
  intro t x y h
  exact decode ((arc_law t x y).mp h)

theorem read_law : ReadLaw := by
  rintro d e t x y _ ⟨dom,h⟩
  have a := ((system_law _ _ _ _ _).mp ((meeting_law _ _ _ _ _ dom).mpr h)).1
  unfold eqZ mulZ at a
  unfold eqZ mulZ subZ
  grind

theorem single_law : SingleLaw := by
  intro d e a b t x y pt h g
  have p := (side_law _ _ _ _ _ pt h).1
  have k := (read_law _ _ _ _ _ pt h)
  have j := (read_law _ _ _ _ _ pt g)
  unfold eqZ mulZ subZ at k j
  have l := congrArg (fun z => a*z) k
  have r := congrArg (fun z => d*z) j
  unfold eqZ mulZ
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (show 0<U t x y from p))
  grind

theorem pivot_law : PivotLaw := by
  unfold PivotLaw both Curve eqZ ltZ
  decide

theorem outside_law : OutsideLaw := by
  constructor
  · intro h
    have m := inverse_law _ _ _ h
    have k := (side_law _ _ _ _ _ h.1 m).2
    exact (Int.not_le_of_gt (show 0<Along h2 westX c308 from k)) (by decide)
  · intro h
    have k := (inverse_law _ _ _ h).1.2.2
    exact (by decide : ¬ P whole blueX blueY ≤ U whole blueX blueY) k

theorem pole_law : PoleLaw := by
  unfold PoleLaw both Curve eqZ deny
  decide

end Hyperbola
