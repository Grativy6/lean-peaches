import MovingJoint
namespace TwoMidpoints
open SunflowerGaps OneBend BentTrial GentleTurn Clearance FiveCorners SevenGate PivotBound MovingJoint

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
abbrev Family := Zed → Zed → Prop
def allFamilies (p : Family → Prop) := ∀ w, p w
def aN : Zed := 339366
def bN : Zed := 451
def aK : Zed := 189012
def bK : Zed := 1623
def s55 : Zed := 55
def s56 : Zed := 56
def c894 : Zed := 894
def c3246 : Zed := 3246
def c8 : Zed := 8

def Diff : Zed → Zed → Zed → Zed → Zed :=
fun d e a b => subZ (mulZ d b) (mulZ a e)

def Change : Zed → Zed → Zed → Zed → Zed :=
fun d e a b => subZ (mulZ (Rise a b) (Run d e)) (mulZ (Rise d e) (Run a b))

def CoverRate : Zed → Zed → Zed → Zed → Zed → Prop :=
fun d e a b h => ltZ (mulZ (mulZ d a) (mulZ h (Change d e a b)))
   (mulZ (Diff d e a b) (mulZ (Run d e) (Run a b)))

def BeatRate : Zed → Zed → Zed → Zed → Zed → Prop :=
fun d e a b h => ltZ (mulZ (Diff d e a b) (mulZ (Run d e) (Run a b)))
   (mulZ (mulZ d a) (mulZ h (Change d e a b)))

def AtMost : Zed → Zed → Zed → Zed → Prop :=
fun d e n k => leZ (mulZ n (Run d e)) (mulZ k (Rise d e))

def Meets : Spot → Spot → Spot → Zed → Zed → Prop :=
fun c a b n k => leZ (mulZ n (Product c a b)) (mulZ k (mag (Area c a b)))

def Offered : Zed → Zed → Mask → Zed → Zed → Prop :=
fun d e m n k => someP (fun c => someP (fun a => someP (fun b => both
    (AtWidthRatio d e c a b m) (Meets c a b n k))))

def AnySeven : Zed → Zed → Zed → Zed → Prop :=
fun d e n k => someM (fun m => Offered d e m n k)

def Valid : Family → Prop :=
fun w => both (someZ (fun d => someZ (fun e => w d e)))
  (allZ (fun d => allZ (fun e => imp (w d e) (Domain d e))))

def Frontier : Family → Zed → Zed → Prop :=
fun w n k => allZ (fun d => allZ (fun e => imp (w d e) (AtMost d e n k)))

def Possible : Family → Zed → Zed → Prop :=
fun w n k => allZ (fun d => allZ (fun e => imp (w d e) (AnySeven d e n k)))

def Together : Family → Mask → Zed → Zed → Prop :=
fun w m n k => allZ (fun d => allZ (fun e => imp (w d e) (Offered d e m n k)))

def BestSet : Family → Mask → Prop :=
fun w m => allZ (fun n => allZ (fun k => imp (ltZ zz k)
    (imp (Possible w n k) (Together w m n k))))

def FormulaLaw : Prop :=
allZ (fun d => allZ (fun e =>
  both (eqZ (Rise d e) (subZ (addZ (mulZ aN (mulZ d d)) (mulZ bN (mulZ e d))) (double (mulZ e e))))
       (eqZ (Run d e) (subZ (mulZ aK (mulZ d d)) (mulZ bK (mulZ e d))))))

def SecantLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b =>
  imp (Domain d e) (imp (Domain a b) (imp (ltZ zz (Diff d e a b))
   (both (CoverRate d e a b s55) (BeatRate d e a b s56))))))))

def RescaleLaw : Prop :=
allZ (fun d => allZ (fun e => allN (fun j => allN (fun k =>
  imp (Aligned d e j k) (both
    (eqZ (mulZ (mulZ (castZ j) (castZ j)) (Rise d e)) (mulZ (mulZ d d) (Rise (castZ j) (castZ k))))
    (eqZ (mulZ (mulZ (castZ j) (castZ j)) (Run d e)) (mulZ (mulZ d d) (Run (castZ j) (castZ k)))))))))

def PriceLaw : Prop :=
allZ (fun d => allZ (fun e => allP (fun c => allP (fun a => allP (fun b => allM (fun m =>
  imp (Domain d e) (imp (AtWidthRatio d e c a b m) (both
     (ltZ zz (Product c a b)) (InsideCurve d e c a b)))))))))

def OptimumLaw : Prop :=
allZ (fun d => allZ (fun e =>
  imp (Domain d e) (both (AtWidthRatio d e (Hinge d e) (Gold d e) (Blue d e) (inMask chosen))
    (OnCurve d e (Hinge d e) (Gold d e) (Blue d e)))))

def OnlyLaw : Prop :=
allZ (fun d => allZ (fun e => allP (fun c => allP (fun a => allP (fun b => allM (fun m =>
  imp (Domain d e) (imp (AtWidthRatio d e c a b m)
    (imp (OnCurve d e c a b) (Rows m)))))))))

def TestLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun n => allZ (fun k =>
  imp (Domain d e) (imp (ltZ zz k)
   (both (iffP (AnySeven d e n k) (AtMost d e n k))
     (iffP (Offered d e (inMask chosen) n k) (AtMost d e n k))))))))

def EnvelopeLaw : Prop :=
allFamilies (fun w => allZ (fun n => allZ (fun k =>
  imp (Valid w) (imp (ltZ zz k) (both (iffP (Possible w n k) (Frontier w n k))
     (iffP (Together w (inMask chosen) n k) (Frontier w n k)))))))

def SameSevenLaw : Prop :=
allFamilies (fun w => imp (Valid w) (both (BestSet w (inMask chosen))
    (allM (fun m => imp (BestSet w m) (Rows m)))))

def MarginLaw : Prop :=
allZ (fun d => allZ (fun m =>
  imp (ltZ zz d) (imp (leZ zz m)
   (both (iffP (Domain d (subZ d (double m))) (leZ (mulZ base m) (mulZ gain d)))
    (both (eqZ (Rise d (subZ d (double m)))
      (subZ (subZ (mulZ kappa (mulZ d d)) (mulZ c894 (mulZ m d))) (mulZ c8 (mulZ m m))))
     (eqZ (Run d (subZ d (double m))) (addZ (mulZ rho (mulZ d d)) (mulZ c3246 (mulZ m d)))))))))

def MonotoneLaw : Prop :=
allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b =>
  imp (Domain d e) (imp (Domain a b) (imp (leZ zz (Diff d e a b))
     (AtMost a b (Rise d e) (Run d e))))))))

def BracketLaw : Prop :=
allFamilies (fun w => allZ (fun d => allZ (fun e => allZ (fun a => allZ (fun b =>
  imp (Valid w) (imp (Domain d e) (imp (w a b)
     (imp (allZ (fun j => allZ (fun k => imp (w j k) (leZ zz (Diff d e j k)))))
       (both (Together w (inMask chosen) (Rise d e) (Run d e))
        (allZ (fun n => allZ (fun k => imp (ltZ zz k) (imp (Possible w n k) (AtMost a b n k))))))))))))))

theorem formula_law : FormulaLaw := by
  intro d e
  unfold both eqZ Run Rise XA YA XB YB xA0 yA0 xB0 yB0 aN bN aK bK addZ subZ mulZ double
  grind

private def factor (d e a b : Int) :=
  636035430*d*a-378024*(d*b+e*a)+3246*e*b

private theorem sandwich {d e a b : Int} (u : Domain d e) (v : Domain a b) :
    55*factor d e a b < (189012*d-1623*e)*(189012*a-1623*b) ∧
    (189012*d-1623*e)*(189012*a-1623*b) < 56*factor d e a b := by
  change 0<d ∧ 899*d ≤ 1396*e ∧ e≤d at u
  change 0<a ∧ 899*a ≤ 1396*b ∧ b≤a at v
  have p : 0<2*e-d := by grind
  have q : 0<2*b-a := by grind
  have f := Int.mul_pos p q
  have g := Int.mul_nonneg (Int.le_of_lt p) (Int.sub_nonneg_of_le v.2.2)
  have k := Int.mul_nonneg (Int.sub_nonneg_of_le u.2.2) (Int.le_of_lt q)
  have l := Int.mul_nonneg (Int.sub_nonneg_of_le u.2.2) (Int.sub_nonneg_of_le v.2.2)
  unfold factor
  grind

theorem secant_law : SecantLaw := by
  intro d e a b h k diff
  have eq1 : Change d e a b = Diff d e a b * factor d e a b := by
    unfold Change Diff Run Rise XA YA XB YB xA0 yA0 xB0 yB0 addZ subZ mulZ factor
    grind
  have eq2 : Run d e * Run a b = (d*a)*((189012*d-1623*e)*(189012*a-1623*b)) := by
    unfold Run XA YA XB YB xA0 yA0 xB0 yB0 addZ subZ mulZ
    grind
  have da := Int.mul_pos (show 0<d from h.1) (show 0<a from k.1)
  have m := Int.mul_pos da (show 0 < Diff d e a b from diff)
  obtain ⟨l,r⟩ := sandwich h k
  have low := Int.mul_lt_mul_of_pos_left l m
  have high := Int.mul_lt_mul_of_pos_left r m
  unfold both CoverRate BeatRate ltZ mulZ s55 s56
  rw [eq1,eq2]
  grind

theorem rescale_law : RescaleLaw := by
  intro d e j k eq
  unfold Aligned eqZ castZ mulZ at eq
  have h := congrArg (fun x => x*x) eq
  have t := congrArg (fun x => (j:Int)*d*x) eq
  unfold both eqZ Rise Run XA YA XB YB xA0 yA0 xB0 yB0 subZ mulZ addZ castZ
  grind

theorem price_law : PriceLaw := by
  rintro d e c a b m h ⟨j,k,align,t,n⟩
  have fit : FieldFit j k c a b := ⟨m,t,n⟩
  refine ⟨positive_law _ _ _ _ _ fit,?_⟩
  have bd := PivotBound.bound_law _ _ _ _ _ fit
  obtain ⟨l,r⟩ := rescale_law _ _ _ _ align
  have dp := Int.mul_pos (show 0 < d from h.1) h.1
  have jp : (0:Int) < j := Int.ofNat_lt.mpr t.1
  unfold eqZ castZ mulZ at l r
  unfold InsideCurve leZ mulZ at bd ⊢
  unfold castZ at bd
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos jp jp)
  rw [← Int.mul_assoc (a:=(j:Int)*(j:Int)) (b:=Run d e), r,
    ← Int.mul_assoc (a:=(j:Int)*(j:Int)) (b:=Rise d e),l]
  simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_left bd (Int.le_of_lt dp)

theorem optimum_law : OptimumLaw := by
  intro d e dom
  exact ⟨construction_law _ _ dom,equality_law _ _ dom⟩

theorem only_law : OnlyLaw := by
  intro d e c a b m dom fit h
  obtain ⟨j,k,s,t⟩ := fit
  have l := rescale_law _ _ _ _ s
  apply unique_law j k c a b m t
  unfold OnCurve eqZ mulZ at h ⊢
  unfold castZ
  obtain ⟨l1,l2⟩ := l
  unfold eqZ castZ mulZ at l1 l2
  have dp := Int.mul_pos (show 0 < d from dom.1) dom.1
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt dp)
  rw [← Int.mul_assoc,← l2,Int.mul_assoc,h,← Int.mul_assoc,l1,Int.mul_assoc]

private theorem upper {d e n k : Int} (dom : Domain d e) (hk : ltZ zz k)
    (u : AnySeven d e n k) : AtMost d e n k := by
  obtain ⟨m,c,a,b,t,met⟩ := u
  obtain ⟨p,r⟩ := price_law _ _ _ _ _ _ dom t
  have left := Int.mul_le_mul_of_nonneg_right met (Int.le_of_lt (shape_law d e dom).1)
  have right := Int.mul_le_mul_of_nonneg_left r (Int.le_of_lt hk)
  unfold AtMost leZ mulZ
  apply Int.le_of_mul_le_mul_right _ (show 0<Product c a b from p)
  unfold mulZ at left right
  grind

private theorem lower {d e n k : Int} (dom : Domain d e)
    (can : AtMost d e n k) : Offered d e (inMask GentleTurn.chosen) n k := by
  obtain ⟨fit,equal⟩ := optimum_law _ _ dom
  refine ⟨_,_,_,fit,?_⟩
  have p := (price_law _ _ _ _ _ _ dom fit).1
  have a := Int.mul_le_mul_of_nonneg_right can (Int.le_of_lt p)
  unfold Meets leZ mulZ
  apply Int.le_of_mul_le_mul_left _ (show 0<Run d e from (shape_law _ _ dom).1)
  unfold OnCurve eqZ mulZ at equal
  unfold mulZ at a
  rw [Int.mul_left_comm (a:=Run d e) (b:=k), equal]
  grind

theorem test_law : TestLaw := by
  intro d e n k dom hk
  exact ⟨⟨upper dom hk,fun a => ⟨_,lower dom a⟩⟩,
    ⟨fun a => upper dom hk ⟨_,a⟩,lower dom⟩⟩

theorem envelope_law : EnvelopeLaw := by
  intro w n k h hk
  exact ⟨⟨fun f d e t => (test_law d e n k (h.2 d e t) hk).1.mp (f d e t),
          fun f d e t => (test_law d e n k (h.2 d e t) hk).1.mpr (f d e t)⟩,
         ⟨fun f d e t => (test_law d e n k (h.2 d e t) hk).2.mp (f d e t),
          fun f d e t => (test_law d e n k (h.2 d e t) hk).2.mpr (f d e t)⟩⟩

theorem same_seven_law : SameSevenLaw := by
  intro w valid
  constructor
  · intro n k hk any
    have pair := envelope_law w n k valid hk
    exact pair.2.mpr (pair.1.mp any)
  · intro m good
    have hk : ltZ zz five := by unfold ltZ;decide
    have any : Possible w nine five := by
      intro d e t
      have h := valid.2 d e t
      exact (test_law _ _ _ _ h hk).1.mpr (Int.le_of_lt (shape_law d e h).2)
    obtain ⟨d,e,u⟩ := valid.1
    obtain ⟨c,a,b,⟨j,k,_,tr⟩,near⟩ := good nine five hk any d e u
    exact roster_law _ _ _ _ _ _ tr near

theorem margin_law : MarginLaw := by
  intro d m pos nn
  unfold ltZ zz at pos
  unfold leZ zz at nn
  unfold Domain both iffP ltZ leZ eqZ minQ normQ base gain kappa rho
    Rise Run XA YA XB YB xA0 yA0 xB0 yB0 c894 c8 c3246 double addZ subZ mulZ zz
  grind

theorem monotone_law : MonotoneLaw := by
  intro d e a b h v le
  change 0 ≤ Diff d e a b at le
  by_cases eq : Diff d e a b = 0
  · have eq1 : Change d e a b = Diff d e a b * factor d e a b := by
      unfold Change Diff Run Rise XA YA XB YB xA0 yA0 xB0 yB0 addZ subZ mulZ factor
      grind
    rw [eq,Int.zero_mul] at eq1
    unfold Change subZ mulZ at eq1
    unfold AtMost leZ mulZ
    grind
  · have p : 0 < Diff d e a b := by grind
    have st := (secant_law _ _ _ _ h v p).2
    have l := Int.mul_pos p (Int.mul_pos (show 0 < Run d e from (shape_law d e h).1)
      (show 0 < Run a b from (shape_law a b v).1))
    have r := Int.mul_pos (show 0<d from h.1) (show 0<a from v.1)
    unfold BeatRate ltZ s56 mulZ at st
    have g := Int.lt_trans l st
    have j : 0 < Change d e a b := by
      by_cases k : Change d e a b ≤ 0
      · have z := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt r) (Int.mul_nonpos_of_nonneg_of_nonpos (by decide : (0:Int)≤56) k)
        exact False.elim ((Int.not_le_of_gt g) z)
      · exact Int.lt_of_not_ge k
    unfold Change subZ mulZ at j
    unfold AtMost leZ mulZ
    grind

theorem bracket_law : BracketLaw := by
  intro w d e a b v h u low
  constructor
  · apply (envelope_law w _ _ v (shape_law d e h).1).2.mpr
    intro j k f
    exact monotone_law d e j k h (v.2 j k f) (low j k f)
  · intro n k hk pass
    exact (envelope_law _ _ _ v hk).1.mp pass a b u

end TwoMidpoints
