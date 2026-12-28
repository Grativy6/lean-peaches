import OneBend
open SunflowerGaps OneBend
namespace BentTrial

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

def report : Field := [(-249,168),(-202,-67),(-236,-150),(-336,-208),(-145,-160),(-253,-241),(-551,-70),(-408,246),(-238,293),(-510,228),(-92,242),(-349,321),(-177,-330),(34,-94),(47,-196),(79,158),(-645,-238),(-332,-426),(24,-288),(131,80),(132,-186),(112,-289),(-546,-437),(-383,-513),(-203,-533),(99,426),(-378,578),(-262,625),(325,16),(-238,-622),(-468,598),(292,242),(165,-458),(-349,661),(369,199),(385,-190),(-179,-721),(115,615),(367,307),(69,-650),(441,-100),(482,-180),(276,-586),(-175,220),(150,-711),(-6,-797),(569,34),(528,336),(-74,850),(14,85),(-168,-434),(114,327),(356,615),(363,-621),(-71,-887),(-306,234),(239,-758),(623,-35),(647,88),(660,-118),(398,690),(635,-320)]
def quartet : Field := [(-510,228),(-249,168),(131,80),(623,-35)]
def seven : Field := quartet ++ [(569,34),(369,199),(99,426)]
def four : Field := [(115,615),(356,615),(-238,293),(-238,-622)]
def c7 : Spot := (8882240,-580059)
def a7 : Spot := (-6860495,3065627)
def b7 : Spot := (1324875,5723105)
def c4 : Spot := (-238,615)
def a4 : Spot := (356,615)
def b4 : Spot := (-238,-622)

theorem size : lengthOf report = 62 := by rfl
theorem marked : hits report (inMask quartet) = 4 := by rfl
theorem round_count : hits report (inMask seven) = 7 := by rfl
theorem exact_count : hits report (inMask four) = 4 := by rfl

def testFour : Field := [(14,85),(-645,-238),(635,-320),(-74,850)]

theorem chosen_in_report : hits report (inMask testFour) = 4 := by rfl

theorem chosen (w : Nat) (hw : w ≤ 1) : ¬ FitsAll w testFour := by
  rintro ⟨m,bend,all⟩
  have ok := (support_law _ _).mp all
  obtain ⟨u,v,h,edge⟩ := edge_law _ _ (14,85) bend (ok _ (by simp [member,testFour]))
  have west := edge (-645,-238) (ok _ (by simp [member,testFour]))
  have east := edge (635,-320) (ok _ (by simp [member,testFour]))
  have north := edge (-74,850) (ok _ (by simp [member,testFour]))
  have pos : u.natAbs+v.natAbs ≠ 0 := by
    intro he
    apply h
    change (u.natAbs:Int)+(v.natAbs:Int) = 0
    rw [← Int.natCast_add,he]
    rfl
  have budget : mulZ (castZ w) (Norm u v) ≤ (u.natAbs:Int)+(v.natAbs:Int) := by
    have bw : (w:Int) ≤ 1 := Int.ofNat_le.mpr hw
    have nn : 0 ≤ (u.natAbs:Int)+(v.natAbs:Int) := by omega
    have hb := Int.mul_le_mul_of_nonneg_right bw nn
    rw [Int.one_mul] at hb
    exact hb
  unfold LowerEdge leZ Dot addZ xx yy at west east north
  change u*14 + v*85 ≤ u*(-645)+v*(-238)+mulZ (castZ w) (Norm u v) at west
  change u*14 + v*85 ≤ u*635+v*(-320)+mulZ (castZ w) (Norm u v) at east
  change u*14 + v*85 ≤ u*(-74)+v*850+mulZ (castZ w) (Norm u v) at north
  have us : (u.natAbs:Int) = u ∨ (u.natAbs:Int) = -u := by omega
  have vs : (v.natAbs:Int) = v ∨ (v.natAbs:Int) = -v := by omega
  have nz : (u.natAbs:Int)+(v.natAbs:Int) ≠ 0 := by omega
  grind

theorem chosen_rounded : ¬ FitsAll 1 testFour := chosen 1 (by decide)
theorem chosen_exact : ¬ FitsAll 0 testFour := chosen 0 (by decide)

theorem straight_four : OneLine 1 (inMask quartet) := by
  refine ⟨88,380,83452,by unfold Proper deny eqZ; decide,?_⟩
  intro p hp
  simp [yes,inMask,quartet] at hp
  rcases hp with h|h|h|h <;> subst p <;> rfl

theorem round_corner : Corner 1 (inMask seven) := by
  refine ⟨13450,c7,a7,b7,?_,?_,?_,?_,?_⟩
  · unfold deny eqZ; decide
  · unfold positive; decide
  · unfold Arm Proper deny eqZ; decide
  · unfold Arm Proper deny eqZ; decide
  intro p hp
  simp [yes,inMask,seven,quartet] at hp
  rcases hp with h|h|h|h|h|h|h <;> subst p
  · refine ⟨(-6860495,3065627),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ; decide
    · unfold Segment both OnLine eqZ inRange; decide
  · refine ⟨(-3354805,2253783),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ; decide
    · unfold Segment both OnLine eqZ inRange; decide
  · refine ⟨(1756195,1070183),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ; decide
    · unfold Segment both OnLine eqZ inRange; decide
  · refine ⟨(8385105,-464933),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ; decide
    · unfold Segment both OnLine eqZ inRange; decide
  · refine ⟨(7646375,450705),?_,Or.inr ?_⟩
    · unfold Cell both Within leZ; decide
    · unfold Segment both OnLine eqZ inRange; decide
  · refine ⟨(4969725,2683145),?_,Or.inr ?_⟩
    · unfold Cell both Within leZ; decide
    · unfold Segment both OnLine eqZ inRange; decide
  · refine ⟨(1324875,5723105),?_,Or.inr ?_⟩
    · unfold Cell both Within leZ; decide
    · unfold Segment both OnLine eqZ inRange; decide

theorem exact_corner : Corner 0 (inMask four) := by
  refine ⟨1,c4,a4,b4,?_,?_,?_,?_,?_⟩
  · unfold deny eqZ; decide
  · unfold positive; decide
  · unfold Arm Proper deny eqZ; decide
  · unfold Arm Proper deny eqZ; decide
  intro p hp
  simp [yes,inMask,four] at hp
  refine ⟨p,?_,?_⟩
  · simp [Cell,Within,both,leZ,mag,castZ,double,subZ,mulZ,prod]
  · rcases hp with h|h|h|h <;> subst p <;> unfold either Segment both OnLine eqZ inRange <;> decide

theorem round_lower : Reaches 1 report 7 := ⟨_,round_corner,round_count⟩
theorem exact_lower : Reaches 0 report 4 := ⟨_,exact_corner,exact_count⟩

theorem exact_scan : yes (Scan 0 0 report) := by rfl

theorem round_scan : yes (FlagTest 1 1 (inMask quartet) report) := by rfl

theorem scarce : Rare 1 report 3 (inMask quartet) := flag_law 1 1 _ report round_scan
theorem round_cap : Cap 1 report 7 :=
  bottleneck_law 1 report 3 4 _ scarce (Nat.le_of_eq marked) (by unfold below;decide)
theorem exact_cap : Cap 0 report 4 := double_law 0 report 2 (bound_law 0 0 report exact_scan)

theorem round_limit (k : Nat) : PossibleSize 1 report k ↔ k ≤ 7 :=
  guarantee_law 1 report 7 k round_cap round_lower
theorem exact_limit (k : Nat) : PossibleSize 0 report k ↔ k ≤ 4 :=
  guarantee_law 0 report 4 k exact_cap exact_lower

theorem eighth : ¬ PossibleSize 1 report 8 := fun h => (by decide : ¬ 8 ≤ 7) ((round_limit 8).mp h)
theorem fifth : ¬ PossibleSize 0 report 5 := fun h => (by decide : ¬ 5 ≤ 4) ((exact_limit 5).mp h)

theorem round_exceptions (k : Nat) : Allowance 1 report k ↔ 55 ≤ k := by
  have h := loss_law 1 report 7 k round_cap round_lower
  change Allowance 1 report k ↔ 62 ≤ 7+k at h
  exact Iff.trans h (by omega)

theorem exact_exceptions (k : Nat) : Allowance 0 report k ↔ 58 ≤ k := by
  have h := loss_law 0 report 4 k exact_cap exact_lower
  change Allowance 0 report k ↔ 62 ≤ 4+k at h
  exact Iff.trans h (by omega)

end BentTrial
