import GentleTurn
open SunflowerGaps OneBend BentTrial GentleTurn
namespace SameSeven
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def Fixed (d : Nat) (c a b : Spot) := Trace 1 d c a b (inMask seven)
def Angle (c a b : Spot) :=
    0 < Product c a b ∧ 207259 * mag (Area c a b) ≤ 104720 * Product c a b
def mid : Spot := (369,199)
def rightmost : Spot := (569,34)

theorem original_group (d : Nat) (c a b : Spot) (h : Fixed d c a b) : Seven d c a b :=
  ⟨inMask seven,h,Nat.le_of_eq round_count.symm⟩

private theorem excludes {d : Nat} {c a b : Spot} (role : Role d c a b)
    (p : Spot) (hr : p ∈ report) (ne : p ∉ quartet) : ¬ Reach d c a p := by
  let f := StripOf 1 d (Ydiff c a) (negZ (Xdiff c a)) c
  have line : OneLine 1 f := arm_law 1 d c a role.1 role.2.1
  have fits : ∀ q, Reach d c a q → yes (f q) := by
    rintro q ⟨z,cell,onSeg⟩
    exact box_law 1 d _ _ c q z cell onSeg.1
  have le := inclusion_law report (inMask quartet) f (fun q _ e =>
    fits q (role.2.2.2.1 q (show q ∈ quartet from of_decide_eq_true e)))
  have bound : 4 ≤ hits report f := Nat.le_trans (Nat.le_of_eq marked.symm) le
  intro r
  rcases scarce f line with low|inside
  · change hits report f ≤ 3 at low;omega
  · exact ne (of_decide_eq_true (inside p hr (fits p r)))

private theorem other {d : Nat} {c a b : Spot} (role : Role d c a b) (h : Fixed d c a b)
    (p : Spot) (hr : p ∈ report) (hp : p ∈ seven) (ne : p ∉ quartet) : Reach d c b p := by
  obtain ⟨z,cell,hit⟩ := h.2.2.2 p (decide_eq_true hp)
  rcases hit with bad|good
  · exact False.elim (excludes role p hr ne ⟨z,cell,bad⟩)
  · exact ⟨z,cell,good⟩

private theorem deviation71 {w d : Nat} (u v : Zed) {p r : Spot} (cell : Cell w d p r) :
    (2*((d:Int)*Dot u v p-Dot u v r)).natAbs ≤ w*d*(u.natAbs+v.natAbs) := by
  let X := double ((d:Int)*xx p-xx r)
  let Y := double ((d:Int)*yy p-yy r)
  have hx : X.natAbs ≤ w*d := Int.ofNat_le.mp cell.1
  have hy : Y.natAbs ≤ w*d := Int.ofNat_le.mp cell.2
  have eq : 2*((d:Int)*Dot u v p-Dot u v r) = u*X+v*Y := by
    unfold Dot addZ mulZ X Y double
    grind
  rw [eq]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
    (Nat.le_of_eq (by grind))

private theorem projected71 {w d : Nat} (pos : positive d) {p r q s : Spot} {u v : Zed}
    (pr : Cell w d p r) (qs : Cell w d q s) (e : Dot u v r ≤ Dot u v s) :
    LowerEdge w u v p q := by
  have lo := Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr (deviation71 u v pr))
  have hv := deviation71 u v qs
  rw [← Int.natAbs_neg] at hv
  have hi := Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr hv)
  unfold LowerEdge leZ Norm addZ mulZ castZ mag
  have pd : 0 < (d:Int) := Int.ofNat_lt.mpr pos
  apply Int.le_of_mul_le_mul_left _ pd
  have eq : (d:Int) * (Dot u v q + (w:Int)*((u.natAbs:Int)+(v.natAbs:Int))) =
      d*Dot u v q + ((w*d*(u.natAbs+v.natAbs) : Nat):Int) := by
    simp only [Int.natCast_mul, Int.natCast_add]
    grind
  rw [eq]
  grind


private theorem along {d : Nat} {c a p q : Spot} (pos : positive d)
    (rp : Reach d c a p) (rq : Reach d c a q) :
    LowerEdge 1 (Ydiff c a) (-Xdiff c a) p q := by
  obtain ⟨z,hz,iz⟩ := rp
  obtain ⟨r,hr,ir⟩ := rq
  have t : Dot (Ydiff c a) (-Xdiff c a) z = Dot (Ydiff c a) (-Xdiff c a) c := iz.1
  have s : Dot (Ydiff c a) (-Xdiff c a) r = Dot (Ydiff c a) (-Xdiff c a) c := ir.1
  exact projected71 pos hz hr (Int.le_of_eq (t.trans s.symm))



private theorem q_bounds {d : Nat} {c a b : Spot} (role : Role d c a b) :
    let x:=Xdiff c a
    let y:=Ydiff c a
    (0<x → -149*x ≤ 640*y ∧ 873*y ≤ -202*x) ∧
    (x<0 → -149*(-x) ≤ 640*(-y) ∧ 873*(-y) ≤ -202*(-x)) := by
  have q := role.2.2.2.1
  have pos := role.1
  have w := q west (by simp [member,west,quartet])
  have e := q east (by simp [member,east,quartet])
  have n := q northQ (by simp [member,northQ,quartet])
  have l := q (-249,168) (by simp [member,quartet])
  have wn := along pos w n
  have nw := along pos n w
  have ew := along pos e l
  have we := along pos l e
  let x := Xdiff c a
  let y := Ydiff c a
  have bySign : (y.natAbs:Int)=y ∨ (y.natAbs:Int) = -y := by omega
  have bxSign : ((-x).natAbs:Int)=x ∨ ((-x).natAbs:Int) = -x := by omega
  simp only [LowerEdge,leZ,Dot,Norm,addZ,mulZ,mag,castZ,xx,yy,west,east,northQ] at wn nw ew we
  dsimp only [x,y] at *
  grind

private theorem t_bounds {d : Nat} {c a b : Spot} (role : Role d c a b) (h : Fixed d c a b) :
    let z:=Xdiff c b
    let w:=Ydiff c b
    (0<z → -166*z ≤ 199*w ∧ 2*w ≤ -z) ∧
    (z<0 → -166*(-z) ≤ 199*(-w) ∧ 2*(-w) ≤ -(-z)) := by
  have m := other role h mid (by decide) (by decide) (by decide)
  have r := other role h rightmost (by decide) (by decide) (by decide)
  have mr := along role.1 m r
  have rm := along role.1 r m
  let x := Xdiff c b
  let y := Ydiff c b
  have bySign : (y.natAbs:Int)=y ∨ (y.natAbs:Int) = -y := by omega
  have bxSign : ((-x).natAbs:Int)=x ∨ ((-x).natAbs:Int) = -x := by omega
  simp only [LowerEdge,leZ,Dot,Norm,addZ,mulZ,mag,castZ,xx,yy,mid,rightmost] at mr rm
  dsimp only [x,y] at *
  grind

private theorem trade (x y z w:Int) (hx:0<x) (hz:0<z)
    (h1 : -149*x ≤ 640*y ∧ 873*y ≤ -202*x) (h2 : -166*z ≤ 199*w ∧ 2*w ≤ -z) :
    0<x*z+y*w ∧ 207259*((x*w-y*z).natAbs:Int) ≤ 104720*(x*z+y*w) := by
  have xz := Int.mul_pos hx hz
  have yw := Int.mul_pos_of_neg_of_neg (by omega : y<0) (by omega : w<0)
  have r := Int.mul_nonneg (by omega : 0 ≤ -z-2*w) (Int.le_of_lt hx)
  have f : x*w-y*z < 0 := by
    have l' := Int.mul_pos (by omega : 0 < x+2*y) hz
    grind
  have u := Int.mul_nonneg (by omega : 0≤ -873*y-202*x) (Int.le_of_lt hz)
  have v := Int.mul_nonneg (by omega : 0≤166*z+199*w) (by omega : 0≤207259*x+104720*y)
  have eq : 199*(104720*(x*z+y*w)+207259*(x*w-y*z)) =
      67157*((-873*y-202*x)*z) + (166*z+199*w)*(207259*x+104720*y) := by grind
  omega

private theorem ordered {d : Nat} {c a b : Spot} (role : Role d c a b) (h : Fixed d c a b) : Angle c a b := by
  have sg := common_side_law _ _ _ _ role
  let x := Xdiff c a
  let y := Ydiff c a
  let z := Xdiff c b
  let w := Ydiff c b
  change 0 < x*z at sg
  have sq := q_bounds role
  change (0 < x → -149*x ≤ 640*y ∧ 873*y ≤ -202*x) ∧
    (x < 0 → -149*(-x) ≤ 640*(-y) ∧ 873*(-y) ≤ -202*(-x)) at sq
  have second := t_bounds role h
  change 0 < x*z+y*w ∧ 207259*((x*w-y*z).natAbs:Int) ≤ 104720*(x*z+y*w)
  by_cases h : 0 < x
  · have k : 0 < z := by
      by_cases e : z ≤ 0
      · exact False.elim ((Int.not_le_of_gt sg) (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt h) e))
      · exact Int.lt_of_not_ge e
    exact trade x y z w h k (sq.1 h) (second.1 k)
  · have k : z < 0 := by
      by_cases e : 0 ≤ z
      · exact False.elim ((Int.not_le_of_gt sg) (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt h) e))
      · exact Int.lt_of_not_ge e
    have j : x < 0 := by
      by_cases e : x=0
      · rw [e,Int.zero_mul] at sg; exact False.elim ((Int.lt_irrefl _) sg)
      · grind
    have le := trade (-x) (-y) (-z) (-w) (by grind) (by grind) (sq.2 j)
      (second.2 k)
    simpa only [Int.neg_mul_neg] using le


theorem lower (d : Nat) (c a b : Spot) (h : Fixed d c a b) : Angle c a b := by
  rcases order_law _ _ _ _ (original_group d c a b h) with role|role
  · exact ordered role h
  · have swap : Fixed d c b a := by
      refine ⟨h.1,h.2.2.1,h.2.1,?_⟩
      intro p e
      obtain ⟨z,cell,touch⟩ := h.2.2.2 p e
      exact ⟨z,cell,Or.symm touch⟩
    have hyp := ordered role swap
    have prod : Product c b a = Product c a b := by unfold Product addZ mulZ;grind
    have cross : Area c b a = -Area c a b := by unfold Area subZ mulZ;grind
    unfold Angle mag at hyp ⊢
    rw [prod,cross,Int.natAbs_neg] at hyp
    exact hyp

def knot : Spot := (34567933,-2251022)
def endA : Spot := (-26706191,11926954)
def endB : Spot := (5161106,22279296)

theorem equality_at_corner :
    207259*mag (Area knot endA endB) = 104720*Product knot endA endB := by decide

theorem witness : Fixed 52360 knot endA endB := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold positive;decide
  · unfold Arm Proper deny eqZ;decide
  · unfold Arm Proper deny eqZ;decide
  intro p hp
  simp [yes,inMask,seven,quartet] at hp
  rcases hp with h|h|h|h|h|h|h <;> subst p
  · refine ⟨(-26706191,11926954),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(-13063820,8770300),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(6849310,4162680),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(32646460,-1806420),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(29766660,1754060),?_,Or.inr ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(19347020,10445820),?_,Or.inr ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(5161106,22279296),?_,Or.inr ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide

theorem sharp : ∃ d c a b, Fixed d c a b ∧
    207259*mag (Area c a b) = 104720*Product c a b :=
  ⟨52360,knot,endA,endB,witness,equality_at_corner⟩

end SameSeven
