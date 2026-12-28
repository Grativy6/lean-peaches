import Hyperbola
namespace BendTrace
open SunflowerGaps OneBend BentTrial GentleTurn Clearance FiveCorners SevenGate PivotBound MovingJoint TwoMidpoints OptimalJoint Hyperbola

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def chordA : Zed := 74065550719
def chordB : Zed := 181074119525
def chordC : Zed := 78198924542211
def bowK : Zed := 333987753288
def lowerPrice : Zed := 8997
def upperPrice : Zed := 8998
def middleE : Zed := 2295
def laterD : Zed := 1396000000
def laterE : Zed := 1147470677
def lastN : Zed := 661926281058
def detCoef : Zed := 3689228722819248

def Chord : Zed → Zed → Zed → Zed :=
fun t x y => subZ (addZ (mulZ chordB y) (mulZ chordC t)) (mulZ chordA x)

def Bow : Zed → Zed → Zed :=
fun d e => Chord (double (Rise d e)) (HX d e) (HY d e)

def Tail : Zed → Zed → Zed :=
fun d e => subZ (mulZ normQ e) (mulZ minQ d)

def Interior : Zed → Zed → Prop :=
fun d e => both (ltZ e d) (ltZ zz (Tail d e))

def SquaredNorm : Zed → Zed :=
fun n => mulZ (Sq n) (addZ (Sq chordA) (Sq chordB))

def Further : Zed → Zed → Zed → Zed → Prop :=
fun d e a b => ltZ (mulZ (Bow d e) (Rise a b)) (mulZ (Bow a b) (Rise d e))

def TripleArea : Zed → Zed → Zed → Zed → Zed → Zed → Zed :=
fun d e a b j k => addZ
  (subZ (mulZ (HX d e) (subZ (mulZ (HY a b) (double (Rise j k))) (mulZ (HY j k) (double (Rise a b)))))
        (mulZ (HY d e) (subZ (mulZ (HX a b) (double (Rise j k))) (mulZ (HX j k) (double (Rise a b))))))
  (mulZ (double (Rise d e)) (subZ (mulZ (HX a b) (HY j k)) (mulZ (HX j k) (HY a b))))

def BendLaw : Prop :=
allZ (fun d => allZ (fun e =>
  eqZ (Bow d e) (mulZ bowK (mulZ (subZ d e) (Tail d e)))))

def EndsLaw : Prop :=
both (eqZ (Bow whole whole) zz) (eqZ (Bow normQ minQ) zz)

def StrictLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (iffP (Interior d e) (ltZ zz (Bow d e)))))

def DepthLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e)
    (both (leZ zz (Bow d e)) (ltZ (Sq (mulZ lowerPrice (Bow d e))) (SquaredNorm (double (Rise d e)))))))

def MiddleLaw : Prop :=
both (Domain base middleE)
   (ltZ (SquaredNorm (double (Rise base middleE))) (Sq (mulZ upperPrice (Bow base middleE))))

def LaterLaw : Prop :=
both (Domain laterD laterE) (both (ltZ zz (Diff laterD laterE base middleE))
     (Further base middleE laterD laterE))

def CompareLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b =>
  eqZ (mulZ (Sq gain) (subZ (mulZ (Bow d e) (Rise a b)) (mulZ (Bow a b) (Rise d e))))
     (mulZ bowK (mulZ
       (subZ (mulZ (subZ d e) (Tail a b)) (mulZ (subZ a b) (Tail d e)))
       (subZ (mulZ kappa (mulZ (Tail d e) (Tail a b)))
             (mulZ lastN (mulZ (subZ d e) (subZ a b))))))))))

def DeterminantLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b => allZ (fun j => allZ (fun k =>
  eqZ (TripleArea d e a b j k)
    (mulZ detCoef (mulZ (Diff d e a b) (mulZ (Diff d e j k) (Diff a b j k))))))))))

def NoThreeLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b => allZ (fun j => allZ (fun k =>
  imp (ltZ zz (Diff d e a b)) (imp (ltZ zz (Diff d e j k))
   (imp (ltZ zz (Diff a b j k)) (ltZ zz (TripleArea d e a b j k))))))))))

theorem bend_law : BendLaw := by
  intro d e
  unfold Bow Chord Tail HX HY Rise LevelA LevelB XA YA XB YB
    chordA chordB chordC bowK minQ normQ c308 m379 c874 c1078 xA0 yA0 xB0 yB0
    eqZ double addZ subZ mulZ
  grind

theorem ends_law : EndsLaw := by
  unfold EndsLaw both eqZ
  decide

private theorem nn {d e : Int} (dom : Domain d e) : 0 ≤ Bow d e := by
  change 0<d ∧ 899*d ≤ 1396*e ∧ e≤d at dom
  have a : 0 ≤ Tail d e := Int.sub_nonneg_of_le dom.2.1
  have b := Int.sub_nonneg_of_le dom.2.2
  rw [show Bow d e = bowK*((d-e)*Tail d e) from bend_law d e]
  exact Int.mul_nonneg (by decide) (Int.mul_nonneg b a)

theorem strict_law : StrictLaw := by
  intro d e dom
  change 0<d ∧ 899*d ≤ 1396*e ∧ e≤d at dom
  change (e < d ∧ 0 < Tail d e) ↔ 0 < Bow d e
  rw [show Bow d e = bowK*((d-e)*Tail d e) from bend_law d e]
  have a : 0 ≤ Tail d e := Int.sub_nonneg_of_le dom.2.1
  constructor
  · rintro ⟨k,g⟩
    exact Int.mul_pos (by decide) (Int.mul_pos (Int.sub_pos_of_lt k) g)
  · intro p
    have ne : e ≠ d := fun h => by rw [h,Int.sub_self,Int.zero_mul,Int.mul_zero] at p; exact Int.lt_irrefl _ p
    have nz : Tail d e ≠ 0 := fun h => by rw [h,Int.mul_zero,Int.mul_zero] at p; exact Int.lt_irrefl _ p
    grind

-- Completing the square bounds the bow without evaluating a square root.
private theorem gap {d e : Int} (hd : 0<d) :
    8997 * Bow d e < 195636250641 * (Rise d e + Rise d e) := by
  have eq : 16779290436218637168 *
      (195636250641*(Rise d e + Rise d e) - 8997*Bow d e) =
      (8389645218109318584*e-6896041074584173938*d)*(8389645218109318584*e-6896041074584173938*d)
      + 125565744434974726649627588240124*(d*d) := by
    rw [show Bow d e = bowK*((d-e)*Tail d e) from bend_law d e]
    unfold Tail Rise XA YA XB YB bowK minQ normQ xA0 yA0 xB0 yB0 addZ subZ mulZ
    grind
  have sq (x : Int) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -x := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn
  have pos := Int.mul_pos hd hd
  have t := sq (8389645218109318584*e-6896041074584173938*d)
  grind

theorem depth_law : DepthLaw := by
  intro d e dom
  have a := nn dom
  have r : 0 < Rise d e := by
    have h := shape_law d e dom
    change 0< Run d e ∧ 9 * Run d e < 5 * Rise d e at h
    grind
  have g := gap (e:=e) (show 0 < d from dom.1)
  have gt : 0 < Rise d e + Rise d e := Int.add_pos r r
  have l := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt g) (Int.mul_nonneg (by decide : (0:Int)≤8997) a)
  have f := Int.mul_lt_mul_of_pos_right g (Int.mul_pos (by decide : (0:Int) < 195636250641) gt)
  have p := Int.mul_pos gt gt
  refine ⟨a,?_⟩
  unfold ltZ SquaredNorm Sq chordA chordB lowerPrice double mulZ addZ
  grind

theorem middle_law : MiddleLaw := by
  unfold MiddleLaw Domain both ltZ leZ
  decide

theorem later_law : LaterLaw := by
  unfold LaterLaw Domain Further both ltZ leZ
  decide

theorem compare_law : CompareLaw := by
  intro d e a b
  rw [show Bow d e = bowK*((d-e)*Tail d e) from bend_law d e,
    show Bow a b = bowK*((a-b)*Tail a b) from bend_law a b]
  unfold eqZ Sq Tail Rise XA YA XB YB kappa lastN gain bowK minQ normQ xA0 yA0 xB0 yB0 addZ subZ mulZ
  grind

theorem determinant_law : DeterminantLaw := by
  intro d e a b j k
  unfold eqZ TripleArea Diff HX HY Rise LevelA LevelB XA YA XB YB
    detCoef c308 m379 c874 c1078 xA0 yA0 xB0 yB0 double addZ subZ mulZ
  grind

theorem no_three_law : NoThreeLaw := by
  intro d e a b j k u v w
  have eq := determinant_law d e a b j k
  unfold eqZ at eq
  change 0 < TripleArea d e a b j k
  rw [eq]
  exact Int.mul_pos (by decide : 0 < detCoef) (Int.mul_pos u (Int.mul_pos v w))

end BendTrace
