import ThreeOnOne

namespace SameGaps
open SunflowerGaps OneBend

def Slide : Zed → Zed → Zed → Spot → Spot :=
fun h i j x => Nudge (Stretch h x) i j

def CutX : Spot → Spot → Spot → Zed :=
fun a b p => negZ (mulZ (Area a b p) (Unit (Ydiff a b)))

def CutY : Spot → Spot → Spot → Zed :=
fun a b p => mulZ (Area a b p) (Unit (Xdiff a b))

def Across : Nat → Spot → Spot → Spot → Prop :=
fun w a b p => leZ (Area a b p) (mulZ (castZ w) (Length1 a b))

def ExistsEdge : Nat → Spot → Spot → Spot → Spot → Prop :=
fun w a b c p => either (Across w a b p) (either (Across w b c p) (Across w c a p))

def OffsetLaw : Prop :=
allN (fun w => allN (fun d0 => allZ (fun i => allZ (fun j => allP (fun p => imp (leZ (mag (double i)) (castZ (prod w d0))) (imp (leZ (mag (double j)) (castZ (prod w d0)))
   (Cell w d0 p (Slide (castZ d0) i j p))))))))

def StraightLaw : Prop :=
allZ (fun h => allZ (fun i => allZ (fun j => allP (fun a => allP (fun b => allP (fun p => imp (eqZ h (double (Length1 a b))) (imp (eqZ i (CutX a b p)) (imp (eqZ j (CutY a b p))
  (Flat (Slide h i j a) (Slide h i j b) (Slide h (negZ i) (negZ j) p))))))))))

def TouchLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun p => imp (Far w a b p) (BoxThree w a b p)))))

def ExitLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (ltZ zz (Area a b p)) (imp (Across w a b p) (Quad w a b c p)))))))

def ThresholdLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Strict a b c p) (iffP (Quad w a b c p) (ExistsEdge w a b c p)))))))

theorem offset_law : OffsetLaw := by
  intro w d i j p f g
  have one (x y : Int) (h : mag (double y) ≤ castZ (prod w d)) :
      Within w d x ((d:Int)*x+y) := by
    unfold Within leZ castZ mulZ subZ
    rw [show double ((d:Int)*x-(d*x+y))= -(double y) by unfold double;grind]
    simpa only [mag,castZ,Int.natAbs_neg] using h
  exact ⟨one _ _ f,one _ _ g⟩

theorem straight_law : StraightLaw := by
  intro h i j a b p x y z
  have k : Xdiff a b*Unit (Xdiff a b)=mag (Xdiff a b) := (unit_law _).1
  have l : Ydiff a b*Unit (Ydiff a b)=mag (Ydiff a b) := (unit_law _).1
  have tilt : Xdiff a b*j-Ydiff a b*i=Area a b p*Length1 a b := by
    unfold eqZ CutX negZ mulZ at y
    unfold eqZ CutY mulZ at z
    unfold Length1 Norm addZ
    rw [←k,←l,y,z]
    grind
  have eq : Area (Slide h i j a) (Slide h i j b) (Slide h (-i) (-j) p)=
      h*(h*Area a b p-2*(Xdiff a b*j-Ydiff a b*i)) := by
    unfold Slide Area Nudge Stretch Xdiff Ydiff xx yy pt addZ mulZ subZ
    simp only
    grind
  change h=Length1 a b+Length1 a b at x
  unfold Flat eqZ zz negZ
  rw [eq,tilt,x]
  grind

theorem touch_law : TouchLaw := by
  rintro w a b p ⟨len,lo,cap⟩
  let d := (double (Length1 a b)).toNat
  let i := CutX a b p
  let j := CutY a b p
  have d0 : 0<Length1 a b := len
  have dpos : positive d := by unfold positive d double;grind
  have e : (d:Int)=double (Length1 a b) :=
    Int.toNat_of_nonneg (by unfold double;grind)
  have x : mag (double i) ≤ castZ (prod w d) := by
    have hx := (unit_law (Ydiff a b)).2
    change 0≤Area a b p at lo
    change Area a b p≤(w:Int)*Length1 a b at cap
    unfold prod castZ
    rw [Int.natCast_mul,e]
    rcases hx with hx|hx
    · change Unit (Ydiff a b)=1 at hx
      unfold i CutX negZ mulZ double
      rw [hx,Int.mul_one]
      have t : -Area a b p + -Area a b p = -(Area a b p+Area a b p) := by grind
      rw [t]
      unfold mag
      rw [Int.natAbs_neg,Int.natAbs_of_nonneg (by grind),Int.mul_add]
      grind
    · change Unit (Ydiff a b)= -1 at hx
      unfold i CutX negZ mulZ double mag
      rw [hx,Int.mul_neg,Int.mul_one,Int.neg_neg,Int.natAbs_of_nonneg (by grind),Int.mul_add]
      grind
  have y : mag (double j) ≤ castZ (prod w d) := by
    have hy := (unit_law (Xdiff a b)).2
    change 0≤Area a b p at lo
    change Area a b p≤(w:Int)*Length1 a b at cap
    unfold prod castZ
    rw [Int.natCast_mul,e]
    rcases hy with hy|hy
    · change Unit (Xdiff a b)=1 at hy
      unfold j CutY mulZ double mag
      rw [hy,Int.mul_one,Int.natAbs_of_nonneg (by grind),Int.mul_add]
      grind
    · change Unit (Xdiff a b)= -1 at hy
      unfold j CutY mulZ double mag
      rw [hy,Int.mul_neg,Int.mul_one,show -Area a b p + -Area a b p = -(Area a b p+Area a b p) by grind,
        Int.natAbs_neg,Int.natAbs_of_nonneg (by grind),Int.mul_add]
      grind
  have flip (q : Zed) : mag (double (-q))=mag (double q) := by
    rw [show double (-q) = -(double q) by unfold double;grind]
    simp [mag]
  refine ⟨d,_,_,_,dpos,offset_law _ _ _ _ a x y,offset_law _ _ _ _ b x y,
    offset_law _ _ (-i) (-j) p (by rw [flip];exact x) (by rw [flip];exact y),?_⟩
  exact straight_law _ _ _ _ _ _ e rfl rfl

theorem exit_law : ExitLaw := by
  intro w a b c p h r
  have e : 0<Length1 a b := by
    change 0<Area a b p at h
    by_cases f : Xdiff a b=0 ∧ Ydiff a b=0
    · unfold Area subZ mulZ at h
      rw [f.1,f.2,Int.zero_mul,Int.zero_mul] at h
      grind
    unfold Length1 Norm addZ mag
    have z : (Xdiff a b).natAbs + (Ydiff a b).natAbs ≠ 0 := by
      intro t
      exact f ⟨Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp t).1,
        Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp t).2⟩
    rw [←Int.natCast_add]
    exact Int.ofNat_lt.mpr (Nat.pos_of_ne_zero z)
  exact repeat_law _ _ _ _ _ (aligned_law _ _ _ _ c
    (touch_law _ _ _ _ ⟨e,Int.le_of_lt h,r⟩))

theorem threshold_law : ThresholdLaw := by
  rintro w a b c p ⟨f,g,h⟩
  constructor
  · intro q
    by_cases x : Across w a b p
    · exact Or.inl x
    by_cases y : Across w b c p
    · exact Or.inr (Or.inl y)
    by_cases z : Across w c a p
    · exact Or.inr (Or.inr z)
    unfold Across leZ at x y z
    exact False.elim (no_law _ _ _ _ _
      ⟨Int.lt_of_not_ge x,Int.lt_of_not_ge y,Int.lt_of_not_ge z⟩ q)
  · rintro (x|x|x)
    · exact exit_law _ _ _ _ _ f x
    · exact (rotate_law _ _ _ _ _).mpr (exit_law _ _ _ _ _ g x)
    · exact (rotate_law _ _ _ _ _).mp (exit_law _ _ _ _ _ h x)

end SameGaps
